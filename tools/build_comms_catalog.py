#!/usr/bin/env python3
"""
Build the Comms catalog: catalog.json, the radio sites on the map and the nets on them.

The plugin reads this from https://mapdepot.takwerx.org/comms/catalog.json and carries
a copy in its APK (app/src/main/assets/catalog.json) as the fallback. Adding a site or
a net is a row in a source below, never a plugin release.

Two tables, joined by net designator:

  nets      one row per net that is on at least one site: the
            designator ("CDF C5"), its name and its agency. A net exists here
            only because a site carries it.
  sites     where: name, coordinates, county, ground elevation, manager.
  channels  one net on one site: designator, site, callsign, the tone used AT THAT
            SITE, notes, source, as-of date. A channel never restates a frequency.

Where comes from GIS -- the Cal OES FIRENET and CESRS relay services and the USFS
communications-site layer -- from the NWS feed of NOAA Weather Radio transmitters,
and from the operator's own rows in sites.csv. What is on a site comes from the
FIRENET and CESRS attributes, the NWR feed and sites.csv.

Frequencies are the mobile's view throughout, the way a radio is programmed: rx is
what you listen on (the repeater's output), tx is what you transmit on. The Cal OES
services name them from the repeater's side and are swapped on the way in.

Usage:
    ./build_comms_catalog.py --out ../app/src/main/assets/catalog.json
    ./build_comms_catalog.py --dry-run                 # fetch, parse, report only
    ./build_comms_catalog.py --out catalog.json --upload   # and rclone to R2
    ./build_comms_catalog.py --out catalog.json --coverage coverage --coverage-states IL,CA
                                                       # and the NWR footprints beside it

Network fetches are cached under
~/.cache/takwerx-comms/ ; --refresh throws the cache away.
"""

import argparse
import concurrent.futures
import csv
import datetime
import hashlib
import io
import json
import math
import os
import re
import shutil
import struct
import subprocess
import sys
import urllib.parse
import zipfile

REMOTE = "r2:mapdepot/comms"
UA = "Comms-catalog/0.1 (takwerx)"
CACHE = os.path.expanduser("~/.cache/takwerx-comms")
# Parallel county and elevation lookups. Modest: the USGS point services are
# shared and the first build of a thousand sites was the one that was slow.
LOOKUP_THREADS = 12
HERE = os.path.dirname(os.path.abspath(__file__))
FORMAT = 1


CALOES = "https://services.arcgis.com/BLN4oKB0N1YSgvY8/arcgis/rest/services"
FIRENET_RELAYS = CALOES + "/FIRENET_Mobile_Relays/FeatureServer/0"
FIRENET_STATE = CALOES + "/FIRENET_Mobile_Relay_State/FeatureServer/0"
CESRS = CALOES + "/CESRS_Relay_Stations/FeatureServer/0"
USFS_SITES = "https://apps.fs.usda.gov/arcx/rest/services/EDW/EDW_SpecialUsesCommunicationsSites_01/MapServer/0"
# The feed behind weather.gov/nwr/station_listing: every NOAA Weather Radio
# transmitter with its position, frequency, power, forecast office, live status and
# the counties its SAME alerts cover. US government work, so public domain.
NWR_FEED = "https://www.weather.gov/source/nwr/JS/ccl-data.js"
NWR_LISTING = "https://www.weather.gov/nwr/station_listing"
NWR_SITE_PAGE = "https://www.weather.gov/nwr/sites?site=%s"
# One ESRI shapefile per transmitter: the modelled reception footprint NWS draws on
# the station page, WGS84, a single multipolygon with the terrain shadows as holes.
NWR_SHAPE = "https://www.weather.gov/source/nwr/shape/%s.zip"
EPQS = "https://epqs.nationalmap.gov/v1/json"
TIGER_COUNTY = "https://tigerweb.geo.census.gov/arcgis/rest/services/TIGERweb/State_County/MapServer/1"

# The California standard 32 tones (MACS 441-1, "California Standard 32 Tones / 32 NACs").
# CAL FIRE, FIRESCOPE, BLM, BIA and USFS in California all number them this way, and
# the call plans say "Tone 8" as often as "103.5".
TONES = {
    1: 110.9, 2: 123.0, 3: 131.8, 4: 136.5, 5: 146.2, 6: 156.7, 7: 167.9, 8: 103.5,
    9: 100.0, 10: 107.2, 11: 114.8, 12: 127.3, 13: 141.3, 14: 151.4, 15: 162.2, 16: 192.8,
    17: 67.0, 18: 71.9, 19: 74.4, 20: 77.0, 21: 79.7, 22: 82.5, 23: 85.4, 24: 88.5,
    25: 91.5, 26: 94.8, 27: 97.4, 28: 118.8, 29: 173.8, 30: 179.9, 31: 186.2, 32: 203.5,
}
TONE_NUMBER = {v: k for k, v in TONES.items()}


def tone_number(hz, st):
    """
    The plan's number for a tone, or None.

    The number belongs to the plan, not to the frequency, so only California's rows
    get California's numbers. Boise's interagency plan numbers its tones too, agrees
    with this table for 1 to 8 and then does not: 100.0 Hz is Tone 9 here and Tone
    11 there, where Tone 9 is 179.9 (takwerx/comms#2). A row from anywhere else is
    printed with its frequency and no number.
    """
    return TONE_NUMBER.get(hz) if st == "CA" and isinstance(hz, float) else None

# Which agency a net designator belongs to, from its prefix. The site filter in the
# plugin counts a site under every agency whose net it carries, so this is what
# "CAL FIRE (61)" means.
NET_AGENCY = [
    (re.compile(r"^CDF\b|^CDFA"), "CAL FIRE"),
    # CAL FIRE unit local nets, by unit designator. LAC, ORC, VNC, XSD and the like
    # are county departments and stay "Local".
    (re.compile(r"^(AEU|BDU|BEU|BTU|CZU|FKU|HUU|LMU|LNU|MEU|MMU|MRN|NEU|RRU|SBC|SCU|SHU|SKU|SLU|TCU|TGU|TUU)\b"), "CAL FIRE"),
    (re.compile(r"^NIFC\b|^AG-|^AIRGUARD|^IA "), "NIFC"),
    (re.compile(r"^OES\b|^CESRS"), "Cal OES"),
    (re.compile(r"^VFIRE|^VTAC|^VCALL|^CALCORD|^VMED|^UTAC|^UCALL|^8TAC|^8CALL|^NIFOG"), "Interop"),
]

S = lambda **k: k  # noqa: E731


# ---- fetching ----------------------------------------------------------------------


def credit_rows(catalog, name):
    """Put one credit on everything that came from a --rows file.

    The operator's instruction, 2026-09-12: the source material stays out of the
    public repo, but the data read from it can be published. A catalog that names
    the books channel by channel would carry those names into the repo, the zip and
    the depot, so a published build credits the rows once, under a name of the
    operator's choosing, and the web services keep their own titles and URLs
    because those are public and worth citing.
    """
    from_rows = {s["id"] for s in catalog["sources"] if s["title"].startswith("Operator rows (")}
    titles = {s["title"] for s in catalog["sources"] if s["id"] in from_rows}
    old = {t[len("Operator rows ("):-1] for t in titles}
    seen = 0
    for c in catalog["channels"]:
        if c.get("source") in old or c.get("source") not in {s["title"] for s in catalog["sources"]}:
            c["source"] = name
            seen += 1
    catalog["sources"] = [s for s in catalog["sources"] if s["id"] not in from_rows]
    catalog["sources"].append(S(id=slug(name), title=name, url="",
                               as_of=datetime.date.today().isoformat(),
                               kind="sites+channels"))
    print("credited %d channels to %r; %d row sources dropped from the source list"
          % (seen, name, len(from_rows)))


def net_tone_note(row):
    """Why a net carries no tone, in words, or None when the source does not say.

    A repeater always has one fixed tone. Where this catalog has none, the line has
    to say which kind of nothing it is: a digital trunked channel has no CTCSS tone
    at all, and a plan that withholds one is a tone we do not hold. OST is never the
    answer -- it is a property of a frequency, and a site is not a frequency
    (operator, 2026-09-11).
    """
    note = (row.get("notes") or "").lower()
    if "trunked" in note:
        return "trunked"
    if "not published" in note:
        return "tone not published"
    return None

def cached(key, fetch, refresh=False, binary=False):
    """Run fetch() once and keep its result under the cache directory."""
    os.makedirs(CACHE, exist_ok=True)
    path = os.path.join(CACHE, hashlib.sha1(key.encode()).hexdigest()[:16] + ("" if binary else ".txt"))
    if not refresh and os.path.isfile(path):
        with open(path, "rb" if binary else "r") as f:
            return f.read()
    data = fetch()
    with open(path, "wb" if binary else "w") as f:
        f.write(data)
    return data


def get(url, timeout=120):
    # curl rather than urllib: Homebrew's Python ships without a certificate store,
    # and every host here is HTTPS.
    r = subprocess.run(["curl", "-fsSL", "--max-time", str(timeout), "-A", UA, url], capture_output=True)
    if r.returncode != 0:
        raise RuntimeError("curl %s: exit %d %s" % (url, r.returncode, r.stderr.decode("utf-8", "replace").strip()))
    return r.stdout


def getj(url, refresh=False):
    return json.loads(cached(url, lambda: get(url).decode("utf-8"), refresh))


def arcgis_all(layer, where="1=1", fields="*", refresh=False):
    """Every feature of a layer, WGS84, paging past the server's record cap."""
    out, offset = [], 0
    while True:
        q = urllib.parse.urlencode(dict(where=where, outFields=fields, f="json", returnGeometry="true",
                                        outSR="4326", resultOffset=offset, resultRecordCount=1000))
        d = getj(layer + "/query?" + q, refresh)
        if "error" in d:
            raise RuntimeError("%s: %s" % (layer, d["error"]))
        feats = d.get("features", [])
        out.extend(feats)
        if not d.get("exceededTransferLimit") or not feats:
            return out
        offset += len(feats)


# ---- NOAA Weather Radio coverage footprints --------------------------------------------
# The footprint NWS draws on a station page, as GeoJSON beside the catalog. A thousand
# of them at full resolution are 180 MB, so they are not in catalog.json and never
# will be: they are one file per callsign, for a plugin to fetch the first time a site
# asks for its map and keep, since the model behind them is redrawn rarely if ever.
# Simplified lightly -- 250 m is invisible at the zoom a 40-mile footprint is looked
# at -- and the terrain shadows smaller than a couple of square kilometres dropped.

COVERAGE_TOLERANCE_M = 250
COVERAGE_MIN_RING_KM2 = 2.0


def shp_rings(data):
    """Every ring of every polygon record in a .shp, as [(lon, lat), ...] lists."""
    rings, off = [], 100
    while off + 8 <= len(data):
        _num, ln = struct.unpack(">ii", data[off:off + 8])
        rec = data[off + 8:off + 8 + ln * 2]
        off += 8 + ln * 2
        if len(rec) < 4 or struct.unpack("<i", rec[:4])[0] not in (5, 15, 25):
            continue
        n_parts, n_pts = struct.unpack("<ii", rec[36:44])
        parts = struct.unpack("<%di" % n_parts, rec[44:44 + 4 * n_parts]) + (n_pts,)
        flat = struct.unpack("<%dd" % (2 * n_pts), rec[44 + 4 * n_parts:44 + 4 * n_parts + 16 * n_pts])
        pts = list(zip(flat[0::2], flat[1::2]))
        for i in range(n_parts):
            rings.append(pts[parts[i]:parts[i + 1]])
    return rings


def ring_area_km2(ring):
    """Signed area, km²: negative for a shapefile's clockwise outer ring."""
    lat0 = sum(p[1] for p in ring) / len(ring)
    kx, ky = 111.32 * math.cos(math.radians(lat0)), 110.57
    a = 0.0
    for (x1, y1), (x2, y2) in zip(ring, ring[1:] + ring[:1]):
        a += x1 * kx * y2 * ky - x2 * kx * y1 * ky
    return a / 2


def simplify(ring, tol_deg):
    """Douglas-Peucker, iterative; the first and last points are kept."""
    if len(ring) < 4 or tol_deg <= 0:
        return ring

    def dist(p, a, b):
        (x, y), (x1, y1), (x2, y2) = p, a, b
        dx, dy = x2 - x1, y2 - y1
        if dx == 0 and dy == 0:
            return math.hypot(x - x1, y - y1)
        t = max(0.0, min(1.0, ((x - x1) * dx + (y - y1) * dy) / (dx * dx + dy * dy)))
        return math.hypot(x - x1 - t * dx, y - y1 - t * dy)

    keep = [False] * len(ring)
    keep[0] = keep[-1] = True
    stack = [(0, len(ring) - 1)]
    while stack:
        i, j = stack.pop()
        far, at = 0.0, -1
        for k in range(i + 1, j):
            d = dist(ring[k], ring[i], ring[j])
            if d > far:
                far, at = d, k
        if far > tol_deg:
            keep[at] = True
            stack += [(i, at), (at, j)]
    return [p for p, k in zip(ring, keep) if k]


def point_in_ring(p, ring):
    x, y = p
    inside = False
    for (x1, y1), (x2, y2) in zip(ring, ring[1:] + ring[:1]):
        if (y1 > y) != (y2 > y) and x < (x2 - x1) * (y - y1) / (y2 - y1) + x1:
            inside = not inside
    return inside


def footprint_geojson(callsign, shp, dated):
    """
    The shapefile's rings as one GeoJSON MultiPolygon, holes inside their outers.

    A shapefile winds outer rings clockwise and holes the other way and leaves the
    pairing to the reader; GeoJSON wants each polygon as its outer ring followed by
    its holes, outer counter-clockwise. A hole belongs to the smallest outer ring
    that contains its first point.
    """
    tol_deg = COVERAGE_TOLERANCE_M / 1000.0 / 110.57
    outers, holes = [], []
    for ring in shp_rings(shp):
        a = ring_area_km2(ring)
        if abs(a) < COVERAGE_MIN_RING_KM2:
            continue
        s = simplify(ring, tol_deg)
        if len(s) < 4:
            continue
        s = [[round(x, 4), round(y, 4)] for x, y in s]
        if s[0] != s[-1]:
            s.append(s[0])
        (outers if a < 0 else holes).append((abs(a), s))
    outers.sort(key=lambda t: t[0])
    polys = [[list(reversed(ring))] for _a, ring in outers]
    for _a, hole in holes:
        for i, (_oa, outer) in enumerate(outers):
            if point_in_ring(hole[0], outer):
                polys[i].append(list(reversed(hole)))
                break
    lons = [x for _a, r in outers for x, _y in r]
    lats = [y for _a, r in outers for _x, y in r]
    return S(type="Feature",
             properties=S(callsign=callsign, source="NWS NOAA Weather Radio propagation footprint",
                          url=NWR_SITE_PAGE % callsign, dated=dated,
                          simplified_m=COVERAGE_TOLERANCE_M, min_ring_km2=COVERAGE_MIN_RING_KM2),
             bbox=[min(lons), min(lats), max(lons), max(lats)] if lons else None,
             geometry=S(type="MultiPolygon", coordinates=polys))


def write_coverage(callsigns, out_dir, refresh=False):
    """One GeoJSON per callsign under out_dir, and an index of what is there."""
    os.makedirs(out_dir, exist_ok=True)

    def fetch(cs):
        url = NWR_SHAPE % cs
        try:
            return cs, cached(url, lambda: get(url), refresh, binary=True)
        except Exception as e:  # noqa: BLE001
            return cs, e

    with concurrent.futures.ThreadPoolExecutor(max_workers=LOOKUP_THREADS) as pool:
        fetched = list(pool.map(fetch, sorted(set(callsigns))))
    index, missing = {}, []
    for cs, blob in fetched:
        if isinstance(blob, Exception):
            missing.append(cs)
            continue
        try:
            z = zipfile.ZipFile(io.BytesIO(blob))
            shp_name = next(n for n in z.namelist() if n.lower().endswith(".shp"))
        except Exception:  # noqa: BLE001
            missing.append(cs)
            continue
        # G_IL_Chicago_KWO39_241104.shp: the date the footprint was drawn.
        m = re.search(r"_(\d{2})(\d{2})(\d{2})\.shp$", shp_name)
        dated = "20%s-%s-%s" % m.groups() if m else ""
        feature = footprint_geojson(cs, z.read(shp_name), dated)
        if not feature["geometry"]["coordinates"]:
            missing.append(cs)
            continue
        path = os.path.join(out_dir, cs + ".geojson")
        with open(path, "w") as f:
            json.dump(feature, f, separators=(",", ":"))
        index[cs] = S(file=cs + ".geojson", dated=dated, bbox=feature["bbox"],
                      bytes=os.path.getsize(path))
    with open(os.path.join(out_dir, "index.json"), "w") as f:
        json.dump(S(source=NWR_LISTING, simplified_m=COVERAGE_TOLERANCE_M,
                    min_ring_km2=COVERAGE_MIN_RING_KM2, footprints=index), f, separators=(",", ":"))
    total = sum(v["bytes"] for v in index.values())
    print("coverage: %d footprints written to %s (%d KB)" % (len(index), out_dir, total // 1024))
    if missing:
        print("  %d callsigns with no usable footprint: %s" % (len(missing), " ".join(missing)), file=sys.stderr)


# ---- sites ------------------------------------------------------------------------------

class ToneNumber(ValueError):
    """A tone written as a number, where no table says what the number means."""


def tone_value(s, numbered=True):
    """
    '103.5' -> 103.5; '0.0' -> None (carrier squelch); 'OST' and NACs stay strings.

    A California call plan names a tone by its standard number as often as by its
    frequency, so 'T8', 'tone 8' and a bare '8' resolve through the table. There is
    no ambiguity: every CTCSS tone is 67.0 Hz or higher and carries a decimal, and
    every tone number is 1 to 32.

    Only in California, though. Another plan's 'Tone 9' is another frequency, and
    reading it through this table records a plausible wrong tone with no warning:
    six of Boise's sixteen came out wrong that way. With {@code numbered} false a
    tone number raises ToneNumber instead of being guessed at.
    """
    s = (s or "").strip()
    if s in ("", "0.0", "0", "CSQ", "None", "none", "N/A"):
        return None
    m = re.fullmatch(r"(?:[Tt](?:one)?[ -]?)?(\d{1,2})", s)
    if m and 1 <= int(m.group(1)) <= 32:
        if not numbered:
            raise ToneNumber(s)
        return TONES[int(m.group(1))]
    try:
        v = float(s)
        return v if v > 0 else None
    except ValueError:
        return s


def net_agency(designator):
    for rx, agency in NET_AGENCY:
        if rx.search(designator):
            return agency
    return "Local"


# The two nets that are deliberately on no site.
#
# Everything else in this catalog exists because a mountain carries it, and a net
# with no site is dropped. These two are not a gap in the data: CDF Command 5 and
# Command 11 are incident portables, carried to the fire and set up there, so there
# is no mountain to name and there never will be. Searching for the plugin's own
# headline question -- "closest Command 5" -- and getting silence reads as broken,
# so they are kept, flagged, and never listed or drawn: the pane answers in a line
# of status text instead.
PORTABLE_NETS = [
    dict(id="CDF C5", name="CDF Command 5", agency="CAL FIRE"),
    dict(id="CDF C11", name="CDF Command 11", agency="CAL FIRE"),
]


def slug(s):
    return re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")


def norm_name(s):
    """'MT. LOWE' and 'Mount Lowe' meet here, and so do 'MEADOW CR' and 'Meadow Creek'."""
    k = re.sub(r"\(.*?\)", "", s.upper())
    k = re.sub(r"[^A-Z0-9 ]", " ", k)
    k = re.sub(r"\bMT\b|\bMTN\b|\bMOUNTAIN\b", "MOUNT", k)
    k = re.sub(r"\bPK\b", "PEAK", k)
    k = re.sub(r"\bCRK?\b", "CREEK", k)
    k = re.sub(r"\bPT\b", "POINT", k)
    k = re.sub(r"\bSAINT\b", "ST", k)
    return re.sub(r"\s+", " ", k).strip()


# The words a call plan drops when it is short of room on a map sheet. "MOUNT" is
# the spelling after norm_name, which folds MT, MTN and MOUNTAIN into it -- a
# word listed here as "MOUNTAIN" would never match anything. Not to be confused
# with GENERICS below, which is the title-case list the names-database lookup uses.
DROPPED = ("MOUNT", "PEAK", "RIDGE", "HILL", "BUTTE", "SUMMIT", "POINT", "LOOKOUT")

# Two records, two different names for one repeater: one names the pass a site sits
# on, the other what is built there. No amount of loosening the letters joins a pair
# like that, so each one is written down by hand after it has been checked as one
# place -- same mountain, same tone on the same net.
#
# The pairs are data, not code, and they live with the rows they belong to and
# outside this repo for the same reason the rows do: "<name> = <name>", one per
# line, in comms-site-aliases.txt beside the first --rows file, or wherever
# --same-site points. With no such file every site is filed under its own name.
SAME_SITE = {}


def load_same_site(path):
    if not path or not os.path.exists(path):
        return
    for line in open(path):
        line = line.split("#")[0].strip()
        printed, _, filed = line.partition("=")
        if line and filed.strip():
            SAME_SITE[norm_name(printed)] = filed.strip()
    if SAME_SITE:
        print("site aliases: %d pairs of names that are one site" % len(SAME_SITE))


# A coordinate the operator has corrected by standing at the site, or by knowing
# the mountain better than the source did. A source's own position is taken on
# trust everywhere else, but a source can be a little off and only somebody local
# can say so: the BDC guide puts Jurupa Hill about 160 m south of where it is.
#
# These are data, not code, and live beside the rows for the same reason the rows
# do: "<site name>,<lat>,<lon>,<why>" per line in comms-site-fixes.csv beside the
# first --rows file, or wherever --site-fixes points. A fix is matched on the
# filed name, so it lands whichever source supplied the site and it survives the
# row files being regenerated from their sources.
SITE_FIXES = {}


def load_site_fixes(path):
    if not path or not os.path.exists(path):
        return
    with open(path) as f:
        for row in csv.reader(f):
            if not row or row[0].lstrip().startswith("#") or len(row) < 3:
                continue
            try:
                SITE_FIXES[alias(row[0])] = (float(row[1]), float(row[2]))
            except ValueError:
                continue
    if SITE_FIXES:
        print("site fixes: %d coordinates corrected by hand" % len(SITE_FIXES))


def alias(name):
    """The name this catalog files a site under, normalized."""
    k = norm_name(name)
    return norm_name(SAME_SITE[k]) if k in SAME_SITE else k


def spell_out(n):
    """Pk and Mtn are the same words as Peak and Mountain, written shorter."""
    n = re.sub(r"\bMtn\.?\b", "Mountain", n)
    n = re.sub(r"\bPk\.?\b", "Peak", n)
    n = re.sub(r"\bMt\.?\b", "Mount", n)
    n = re.sub(r"\bLkt\.?\b|\bLO\b", "Lookout", n)
    n = re.sub(r"\bCrk?\.?\b", "Creek", n)
    n = re.sub(r"\bPt\.?\b", "Point", n)
    return re.sub(r"\s+", " ", n).strip()


def title_case(s):
    small = {"of", "the", "and", "at", "de", "la", "del"}
    words = []
    for w in s.lower().split():
        words.append(w if w in small and words else w.capitalize())
    out = " ".join(words)
    out = re.sub(r"\bMt\b\.?", "Mount", out)
    out = re.sub(r"'([A-Z])", lambda m: "'" + m.group(1).lower(), out)
    return out


def haversine(lat1, lon1, lat2, lon2):
    r = 6371008.8
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp, dl = p2 - p1, math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(min(1, math.sqrt(a)))


class Sites:
    """Sites keyed by position: two sources naming the same mountaintop become one site."""

    # Two records this close are one site whatever they are called; with the same
    # normalized name they merge from further, because the USFS layer rounds some
    # coordinates (Santiago Peak is 3 km off the Cal OES point).
    NEAR_M = 500
    SAME_NAME_M = 6000

    def __init__(self):
        self.sites = []
        self.named = {}          # source -> the site names it lists, normalized

    def lists(self, source, names):
        """Record what one source calls its sites, for the guard in find()."""
        self.named.setdefault(source, set()).update(alias(n) for n in names)

    def add(self, name, lat, lon, st, county="", elev_m=None, ant_m=None, manager="", source="", priority=9):
        key = norm_name(name)
        for s in self.sites:
            d = haversine(lat, lon, s["lat"], s["lon"])
            # One source listing two names is listing two sites, however close they
            # sit. One of them has two names 13 m apart carrying the same three
            # channels on a different tone, which is proof they are not the same
            # repeater.
            if source and source in s["sources"] and norm_name(s["name"]) != key:
                continue
            if d <= self.NEAR_M or (d <= self.SAME_NAME_M and norm_name(s["name"]) == key):
                if priority < s["_prio"]:
                    s["name"], s["lat"], s["lon"], s["_prio"] = name, lat, lon, priority
                if county and not s["county"]:
                    s["county"] = county
                if elev_m is not None and s["elev_m"] is None:
                    s["elev_m"] = elev_m
                if ant_m is not None and s["ant_m"] is None:
                    s["ant_m"] = ant_m
                if manager and manager not in s["managers"]:
                    s["managers"].append(manager)
                if source and source not in s["sources"]:
                    s["sources"].append(source)
                return s
        s = S(name=name, lat=round(lat, 5), lon=round(lon, 5), st=st, county=county, elev_m=elev_m, ant_m=ant_m,
              managers=[manager] if manager else [], sources=[source] if source else [], _prio=priority)
        self.sites.append(s)
        return s

    def find(self, name, st, bounds=None, source=""):
        """
        A site already on the map by this name.

        <p>{@code bounds} is the forest or park the row belongs to. Without it a name
        match reaches across the whole state and lands on the wrong mountain:
        Stanislaus and San Bernardino both have a Strawberry Peak, and the Stanislaus
        row attached itself to the San Bernardino site 400 km away. A candidate
        outside the row's own boundary is a different place with the same name.

        <p>Call plans abbreviate, and they do not agree with each other: the CAL FIRE
        command sheets say "Bloomer" and "Hatchet" where the Cal OES layer says
        Bloomer Mountain and Hatchet Mountain, "Pierce" where it says Mount Pierce,
        "Antelope Peak" where it says Antelope Mountain, and "Coldsprings" where it
        says Cold Spring. So the name is tried four ways, loosest last, and each way
        has to land on exactly one site -- because "Red Mountain" is two different
        mountains in this catalog and guessing between them would put a repeater in
        the wrong county.

        <p>The one thing no amount of loosening reaches is a site two records call
        by different names -- one by the pass, the other by what is built on it.
        Those are in {@code SAME_SITE}, one line each, and there are very few.

        <p>Loosening this far needs the guard the merger already has, or it undoes
        it: one source listing two names is listing two sites. One of them gives
        Six Rivers a Horse Mountain and a Horse Ridge on different tones, and with
        the generic gone both read "HORSE", so Horse Ridge landed on Horse Mountain
        and the same source appeared to contradict itself. {@code others} is what
        that source's own list calls something else, and the two readings that strip
        a generic may not reach one of those, however well the letters fit.

        <p>And the last two readings are only safe with somewhere to stand. Taking
        every generic off leaves words like PINE and BLACK that half the mountains
        in the state answer to, so with no boundary at all they put the command
        sheet's Pine Hill on Pine Mountain above Los Angeles and BLM's Blacks on
        Black Peak in Arizona. A row inside a boundary may be read that loosely; a
        row with none gets a leading Mount or a trailing generic and no more.
        """
        def ok(s):
            return s["st"] == st and (bounds is None or (
                bounds[0] <= s["lat"] <= bounds[2] and bounds[1] <= s["lon"] <= bounds[3]))

        key = alias(name)
        others = self.named.get(source, set()) - {key}
        here = [(s, alias(s["name"])) for s in self.sites if ok(s)]
        reads = [lambda k: k, variants]
        if bounds is not None:
            reads += [base_name, squash_name]

        # Loosest last, and each reading has to land on exactly one site. The order
        # matters: Red Mountain and Red Hill are both "RED" once the generic is gone,
        # so the reading that tells them apart gets its answer first.
        for n, read in enumerate(reads):
            want = read(key)
            # The guard belongs on the readings that can swap one generic for
            # another, which is where two real places meet. It does not belong on
            # the first two: an exact match is exact, and variants only ever adds or
            # drops a generic, so it reaches Delilah Lookout from Delilah and never
            # reaches Horse Ridge from Horse Mountain.
            hit = [s for s, k in here if match(read(k), want) and (n < 2 or k not in others)]
            if len(hit) == 1:
                return hit[0]
        return None


def match(a, b):
    """Two readings of a name agree: sets overlap, strings are equal."""
    if isinstance(a, set):
        return bool(a & b)
    return a == b


def variants(k):
    """The name with a leading Mount, or a trailing generic, added."""
    out = {k}
    out.add(k[6:] if k.startswith("MOUNT ") else "MOUNT " + k)
    for g in DROPPED:
        out.add(k + " " + g)
    return out


def base_name(k):
    """The name with a leading Mount and every trailing generic taken off."""
    if k.startswith("MOUNT "):
        k = k[6:]
    w = k.split()
    while len(w) > 1 and w[-1] in DROPPED:
        w.pop()
    return " ".join(w)


def squash_name(k):
    """The bare name with spaces and a plural ignored: Coldsprings is Cold Spring."""
    return base_name(k).replace(" ", "").rstrip("S")


def elevation_m(lat, lon, refresh=False):
    q = urllib.parse.urlencode(dict(x=lon, y=lat, units="Meters", wkid=4326, includeDate="false"))
    try:
        d = getj(EPQS + "?" + q, refresh)
        v = float(d["value"])
        return round(v) if -500 < v < 9000 else None
    except Exception as e:  # noqa: BLE001
        print("  elevation lookup failed for %.4f,%.4f: %s" % (lat, lon, e), file=sys.stderr)
        return None


GNIS = "https://carto.nationalmap.gov/arcgis/rest/services/geonames/MapServer"
# Landforms (summits, ridges, buttes), then cultural points (towers, locales).
GNIS_LAYERS = (5, 9)
# A repeater is on one of its own forest's mountains, so a candidate this far from
# the rest of that forest's sites is a different mountain with the same name --
# California has a dozen Black Mountains. Los Padres runs 400 km end to end, so the
# cap is generous and anything landing past REVIEW_KM from the anchor is reported.
GNIS_MAX_KM = 250
GNIS_REVIEW_KM = 120
# A repeater sits inside the forest or park it serves, or just outside it on a peak
# that looks into it. The boundary is the real constraint; the anchor is only a
# tiebreak, because a centroid put Yosemite's Mount Hoffmann in Fresno County.
AREA_PAD_KM = 25
# With no boundary to check against (BLM districts, CAL FIRE units) the anchor is all
# there is, so it has to be held tightly.
NO_AREA_MAX_KM = 90

USFS_BOUNDARY = "https://apps.fs.usda.gov/arcx/rest/services/EDW/EDW_ForestSystemBoundaries_01/MapServer/0"
NPS_BOUNDARY = ("https://services1.arcgis.com/fBc8EJBxQRMcHlei/arcgis/rest/services/"
                "NPS_Land_Resources_Division_Boundary_and_Tract_Data_Service/FeatureServer/2")


def area_bounds(area, refresh=False):
    """
    The bounding box of a named forest or park, padded, as (south, west, north, east).

    {@code area} is "USFS:<forest name>" or "NPS:<four-letter unit code>". Web
    Mercator comes back from both services; only the box is wanted, so the corners
    are converted rather than the geometry.
    """
    kind, _, name = area.partition(":")
    pad_km = AREA_PAD_KM
    if kind == "CO":
        # A command sheet names no forest, only the county its dot sits in. That is
        # boundary enough, and a tight one: 5 km of slack for a site on the line and
        # for a dot printed a little off, not the 25 km a forest gets.
        pad_km = 5
        url = TIGER_COUNTY + "/query?" + urllib.parse.urlencode(dict(
            where="NAME='%s County' AND STATE='06'" % name.replace("'", "''"),
            returnExtentOnly="true", f="json"))
    elif kind == "USFS":
        url = USFS_BOUNDARY + "/query?" + urllib.parse.urlencode(dict(
            where="forestname='%s'" % name.replace("'", "''"), returnExtentOnly="true", f="json"))
    elif kind == "NPS":
        # A park may be administered as one unit and mapped as two: Sequoia and
        # Kings Canyon is SEQU plus KICA, so a comma-separated list is a union.
        codes = ",".join("'%s'" % c.strip() for c in name.split(",") if c.strip())
        url = NPS_BOUNDARY + "/query?" + urllib.parse.urlencode(dict(
            where="UNIT_CODE IN (%s)" % codes, returnExtentOnly="true", f="json"))
    else:
        return None
    try:
        e = getj(url, refresh).get("extent")
        if not e:
            return None
        wkid = (e.get("spatialReference") or {}).get("latestWkid") or 4326

        def unproject(x, y):
            if wkid == 4326:
                return y, x
            lon = x / 20037508.34 * 180
            lat = math.degrees(2 * math.atan(math.exp(y / 20037508.34 * math.pi)) - math.pi / 2)
            return lat, lon

        s_lat, w_lon = unproject(e["xmin"], e["ymin"])
        n_lat, e_lon = unproject(e["xmax"], e["ymax"])
        pad = pad_km / 111.0
        return (s_lat - pad, w_lon - pad / max(0.2, math.cos(math.radians(s_lat))),
                n_lat + pad, e_lon + pad / max(0.2, math.cos(math.radians(n_lat))))
    except Exception as ex:  # noqa: BLE001
        print("  boundary lookup failed for %s: %s" % (area, ex), file=sys.stderr)
        return None
GENERICS = ("", " Mountain", " Peak", " Ridge", " Hill", " Butte", " Summit", " Point",
            " Lookout", " Mount")


def gnis(name, state, anchor, refresh=False, bounds=None, max_km=None):
    """
    The nearest USGS-named landform to {@code anchor} whose name starts with
    {@code name}. The guide abbreviates ("Bully Choop" for Bully Choop Mountain), so
    the query is a prefix and the exact name wins ties.

    <p>{@code bounds} is the forest or park the site belongs to: a candidate outside
    it is a different place with the same name, whatever its distance.

    <p>With no anchor the name has to be unambiguous: exactly one place in the state
    answers to it, or nothing is returned. That is what bootstraps a forest whose
    sites are all absent from the GIS layers -- one unambiguous summit anchors the
    rest.

    <p>A radio plan prints its names in capitals and abbreviates the generic --
    SNOWBANK, EAST MTN, MEADOW CR -- and the names database writes Snowbank
    Mountain, East Mountain and Meadow Creek. Its LIKE is case-sensitive, so the
    query is on the upper-cased name, and the abbreviations are spelled out first:
    left as CR, the tail of Meadow Creek past MEADOW CR is "eek", which is no
    generic, and the match was thrown away. Both failed without a word, and an
    Idaho row file written as its plan prints anchored nothing (takwerx/comms#2).

    @return (lat, lon, official name, county, km from the anchor) or None
    """
    base = spell_out(title_case(re.sub(r"\s+", " ", name).strip()))
    base = re.sub(r"\b(Lookout|Benchmark|LKO|BM)\b\.?$", "", base, flags=re.I).strip()
    if not base:
        return None
    like = base.upper().replace("'", "''") + "%"
    best = None
    for layer in GNIS_LAYERS:
        q = urllib.parse.urlencode(dict(
            where="state_alpha='%s' AND UPPER(gaz_name) LIKE '%s'" % (state, like),
            outFields="gaz_name,gaz_featureclass,county_name", f="json",
            returnGeometry="true", outSR="4326", resultRecordCount=200))
        try:
            d = getj(GNIS + "/%d/query?" % layer + q, refresh)
        except Exception as e:  # noqa: BLE001
            print("  names lookup failed for %r: %s" % (name, e), file=sys.stderr)
            continue
        for f in d.get("features", []):
            g = f.get("geometry") or {}
            pts = g.get("points") or ([[g["x"], g["y"]]] if "x" in g else [])
            a = f["attributes"]
            got = (a.get("gaz_name") or "").strip()
            # A prefix match is only the same place when the extra words are a
            # generic: "Black Mountain" yes, "Blackwood Canyon" no.
            tail = got[len(base):].strip()
            if got.lower() != base.lower() and (" " + tail) not in GENERICS:
                continue
            for x, y in pts:
                # The boundary is the first thing asked, with or without an anchor.
                # It used to be asked only when there was one, so "unambiguous" meant
                # unambiguous in the whole state even for a row that had named its
                # county -- and a county is exactly the thing that makes a name like
                # Seigler or Sonoma Mountain unambiguous.
                if bounds is not None and not (bounds[0] <= y <= bounds[2]
                                               and bounds[1] <= x <= bounds[3]):
                    continue
                if anchor is None:
                    # Unambiguous or nothing: two places by this name inside the
                    # boundary and there is no way to tell which one is meant.
                    here = (round(y, 3), round(x, 3))
                    if best is not None and best[5] != here:
                        return None
                    best = ((0, 0), y, x, got, (a.get("county_name") or "").strip(), here)
                    continue
                d_km = haversine(anchor[0], anchor[1], y, x) / 1000.0
                if d_km > (max_km or GNIS_MAX_KM):
                    continue
                score = (0 if got.lower() == base.lower() else 1, d_km)
                if best is None or score < best[0]:
                    best = (score, y, x, got, (a.get("county_name") or "").strip(), None)
    if best is None:
        return None
    return best[1], best[2], best[3], best[4], best[0][1]


def county_of(lat, lon, refresh=False):
    q = urllib.parse.urlencode(dict(geometry="%f,%f" % (lon, lat), geometryType="esriGeometryPoint", inSR=4326,
                                    spatialRel="esriSpatialRelIntersects", outFields="NAME,STATE",
                                    returnGeometry="false", f="json"))
    try:
        # "/query?", not "?": without it this asks the layer to describe itself, which
        # answers 200 with no features, so every county came back empty and silent.
        d = getj(TIGER_COUNTY + "/query?" + q, refresh)
        f = d.get("features") or []
        if not f:
            return "", ""
        a = f[0]["attributes"]
        name = re.sub(r"\s+County$", "", a.get("NAME", ""))
        return name, a.get("STATE", "")
    except Exception as e:  # noqa: BLE001
        print("  county lookup failed for %.4f,%.4f: %s" % (lat, lon, e), file=sys.stderr)
        return "", ""


STATE_FIPS = {
    "01": "AL", "02": "AK", "04": "AZ", "05": "AR", "06": "CA", "08": "CO", "09": "CT", "10": "DE",
    "11": "DC", "12": "FL", "13": "GA", "15": "HI", "16": "ID", "17": "IL", "18": "IN", "19": "IA",
    "20": "KS", "21": "KY", "22": "LA", "23": "ME", "24": "MD", "25": "MA", "26": "MI", "27": "MN",
    "28": "MS", "29": "MO", "30": "MT", "31": "NE", "32": "NV", "33": "NH", "34": "NJ", "35": "NM",
    "36": "NY", "37": "NC", "38": "ND", "39": "OH", "40": "OK", "41": "OR", "42": "PA", "44": "RI",
    "45": "SC", "46": "SD", "47": "TN", "48": "TX", "49": "UT", "50": "VT", "51": "VA", "53": "WA",
    "54": "WV", "55": "WI", "56": "WY", "60": "AS", "66": "GU", "69": "MP", "72": "PR", "78": "VI",
}


def build(args):
    today = datetime.date.today().isoformat()
    sources = []

    # ---- nets --------------------------------------------------------------------
    # Every net in this catalog arrives attached to a site. There is no separate
    # dictionary to start from.
    #
    # MACS 441-1 used to be that dictionary and it was the wrong shape for this
    # plugin. It is the whole California channel plan, so most of what it carries
    # has no repeater location and never will: of the 522 nets it produced, 152
    # were simplex -- car to car, there is no repeater to stand anywhere -- 2 were
    # incident portables, and 140 were repeater pairs whose mountain we do not
    # know. Only 210 were on a site.
    #
    # It also put the same net in twice. The plan writes "RRU 2" where the record
    # that knows the sites writes "RRU2 R", so a search for the plan's spelling
    # found an entry with nine sites hiding behind an identical one with none.
    # Eighteen pairs like that. And its table parse was bleeding the config column
    # into the name ("10 Simplex", "294 Base-Fixed-Mob"), so some rows were not
    # even data.
    #
    # The operator, 2026-09-11: "this is for fixed sites ok? everything needs a
    # site", and then "just get rid of the macs 441 as useful". A net is now
    # whatever a source that places sites says is on one.
    nets = []
    by_id = {}

    def net_key(s):
        """'OES-V1' in the Cal OES layers is 'OES V1' in the plan."""
        s = re.sub(r"\s+", " ", s.strip().upper())
        s = re.sub(r"^OES-V", "OES V", s)
        return s

    sites = Sites()
    channels = []

    # ---- Cal OES FIRENET: mobile relays, state and area ------------------------------
    for layer, title, prio in ((FIRENET_STATE, "Cal OES FIRENET Mobile Relay Sites (state)", 1),
                               (FIRENET_RELAYS, "Cal OES FIRENET Mobile Relays", 2)):
        feats = arcgis_all(layer, refresh=args.refresh)
        print("%s: %d" % (title, len(feats)))
        sources.append(S(id=slug(title), title=title, url=layer, as_of=today, kind="sites+channels"))
        for f in feats:
            a, g = f["attributes"], f["geometry"]
            name = (a.get("F_NAME") or "").strip()
            if not name:
                continue
            site = sites.add(name, g["y"], g["x"], "CA", manager="Cal OES", source=title, priority=prio)
            chan = a.get("CHANNEL") or a.get("F_NAME2") or ""
            if not chan.upper().startswith("OES"):
                chan = ""
            net = net_key(chan) if chan else ""
            dtmf = (a.get("DTMF_NUMB") or "").strip()
            if not dtmf and re.fullmatch(r"\d{3}", (a.get("F_NAME2") or "").strip()):
                dtmf = a["F_NAME2"].strip()
            tone = tone_value((a.get("CTCSS_FREQ") or "").strip())
            tone_num = (a.get("CTCSS_NUMB") or "").strip()
            notes = []
            if dtmf:
                notes.append("DTMF " + dtmf)
            if a.get("LAYER"):
                notes.append({"MR-State": "state mobile relay", "MR-Area": "area mobile relay"}.get(a["LAYER"], a["LAYER"]))
            # The layer names the net and gives its pair. There is no plan to check it
            # against any more, so the first source to name a net defines it and the
            # rest attach to it.
            override = {}
            if net and net not in by_id:
                rep_tx, rep_rx = (a.get("TX_FREQ") or "").strip(), (a.get("RX_FREQ") or "").strip()
                by_id[net] = S(id=net, name=net, agency="Cal OES", rx=rep_tx, tx=rep_rx, rx_tone=None,
                               tx_tone=None, band="N", power="H", mode="A", config="Base-Fixed-Mobile",
                               usage="", remarks=title, portable=False)
                nets.append(by_id[net])
            if net:
                channels.append(S(site=site, net=net, callsign=(a.get("CALLSIGN") or "").strip(), tx_tone=tone,
                                  tx_tone_num=int(tone_num) if tone_num.isdigit() else None, rx_tone=None,
                                  rx_tone_num=None, notes=" · ".join(notes), source=title, as_of=today, **override))

    # ---- Cal OES CESRS: one statewide pair, a tone per mountaintop ---------------------
    feats = arcgis_all(CESRS, refresh=args.refresh)
    title = "Cal OES CESRS Relay Stations"
    print("%s: %d" % (title, len(feats)))
    sources.append(S(id="cesrs", title=title, url=CESRS, as_of=today, kind="sites+channels"))
    # This layer names its net but never describes it, and until MACS 441-1 was
    # dropped the plan supplied the description. Nothing did afterwards, so a build
    # from the public sources alone died on its own consistency check while a build
    # with the operator's rows survived by accident, those rows happening to mention
    # CESRS. The layer defines its own net now, as the FIRENET blocks already do.
    if "CESRS" not in by_id:
        by_id["CESRS"] = S(id="CESRS", name="CESRS", agency="Cal OES", rx="", tx="",
                           rx_tone=None, tx_tone=None, band="N", power="H", mode="A",
                           config="Base-Fixed-Mobile", usage="",
                           remarks="California Emergency Services Radio System", portable=False)
        nets.append(by_id["CESRS"])
    for f in feats:
        a, g = f["attributes"], f["geometry"]
        name = (a.get("MOUNTAIN") or "").strip()
        if not name:
            continue
        name = name.replace("Sugerloaf", "Sugarloaf").replace("Montain", "Mountain")
        county = (a.get("COUNTY") or "").strip().replace("Humbolt", "Humboldt")
        st = "NV" if "Nevada" in (a.get("NOTES") or "") else "CA"
        site = sites.add(name, g["y"], g["x"], st, county=county, manager="Cal OES", source=title, priority=3)
        relay = (a.get("RELAYSINGL") or "").strip()
        tone_num = int(relay) if relay.isdigit() and int(relay) in TONES else None
        notes = []
        route, access = (a.get("ROUTE") or "").strip(), (a.get("ACCESSCODE") or "").strip()
        if route:
            notes.append(route + " route")
        if access:
            notes.append("access " + access)
        pl_a, pl_b = (a.get("PL_A") or "").strip(), (a.get("PL_B") or "").strip()
        if pl_a and pl_a.lower() != "none":
            notes.append("codes " + pl_a + (" / " + pl_b if pl_b and pl_b.lower() != "none" else ""))
        if relay and tone_num is None:
            notes.append("relay " + relay)
        n = (a.get("NOTES") or "").strip()
        if n:
            notes.append(n)
        channels.append(S(site=site, net="CESRS", callsign=(a.get("CALL_SIGN") or "").strip(),
                          tx_tone=TONES.get(tone_num), tx_tone_num=tone_num, rx_tone=None, rx_tone_num=None,
                          notes=" · ".join(notes), source=title, as_of=today))

    # ---- USFS communications sites: where only ---------------------------------------
    title = "USFS Special Uses Communications Sites"
    usfs = arcgis_all(USFS_SITES, where="state='CA'",
                      fields="communications_site_name,national_forest,district,county,state,site_elevation,latitude,longitude,designation",
                      refresh=args.refresh)
    print("%s (CA): %d" % (title, len(usfs)))
    sources.append(S(id="usfs", title=title, url=USFS_SITES, as_of=today, kind="sites"))
    for f in usfs:
        a, g = f["attributes"], f.get("geometry") or {}
        name = (a.get("communications_site_name") or "").strip()
        lat, lon = a.get("latitude") or g.get("y"), a.get("longitude") or g.get("x")
        if not name or lat is None or lon is None:
            continue
        elev = a.get("site_elevation")
        forest = (a.get("national_forest") or "").strip()
        sites.add(title_case(name), float(lat), float(lon), "CA", county=(a.get("county") or "").strip(),
                  elev_m=round(float(elev) * 0.3048) if elev else None,
                  manager="USFS" + (" · " + forest + " NF" if forest else ""), source=title, priority=8)

    # ---- NOAA Weather Radio: seven nets, a thousand transmitters -----------------------
    # Receive only. There is no tone because there is nothing to open: the line says
    # so in words, the way a trunked channel does, rather than reading as a tone this
    # catalog failed to carry. A net is one of the seven frequencies, as a radio
    # programs them (WX1-WX7), and the callsign rides on the channel where the search
    # finds it. Frequencies are nationwide, so the net is the same in every state.
    title = "NOAA Weather Radio transmitters (NWS)"
    nwr_js = cached(NWR_FEED, lambda: get(NWR_FEED).decode("utf-8"), args.refresh)
    nwr = json.loads(nwr_js[nwr_js.index("["):nwr_js.rindex("]") + 1])
    print("%s: %d" % (title, len(nwr)))
    sources.append(S(id="nwr", title=title, url=NWR_LISTING, as_of=today, kind="sites+channels"))

    def tidy(n):
        n = re.sub(r"\bMtn\b\.?", "Mountain", n)
        n = re.sub(r"\bMt\b\.?", "Mount", n)
        n = re.sub(r"\s+", " ", n).strip()
        return title_case(n) if n.isupper() else n

    # Two transmitters on one tower are one site with two nets: "Monterey" and
    # "Monterey Marine" both stand on Mount Umunhum. The shortest name at a position
    # is the site's and the other station's name goes to its channel's notes.
    tower = {}
    for t in nwr:
        try:
            key = (round(float(t.get("lat") or ""), 3), round(float(t.get("lon") or ""), 3))
        except ValueError:
            continue
        name = tidy((t.get("sitename") or t.get("siteloc") or "").strip())
        if name and (key not in tower or len(name) < len(tower[key])):
            tower[key] = name

    nwr_skipped = 0
    nwr_callsigns = []
    coverage_states = {s.strip().upper() for s in (args.coverage_states or "").split(",") if s.strip()}
    for t in nwr:
        lat, lon, freq = (t.get("lat") or "").strip(), (t.get("lon") or "").strip(), (t.get("freq") or "").strip()
        st = (t.get("sitestate") or "").strip().upper()
        if not lat or not lon or not freq or not re.fullmatch(r"[A-Z]{2}", st):
            nwr_skipped += 1
            continue
        net = "WX " + freq
        if net not in by_id:
            by_id[net] = S(id=net, name="NOAA Weather Radio " + freq, agency="NOAA", rx=freq, tx="",
                           rx_tone=None, tx_tone="broadcast, receive only", band="N", power="H", mode="A",
                           config="Base", usage="", remarks="NOAA Weather Radio All Hazards", portable=False)
            nets.append(by_id[net])
        # The site is the station's name -- "Chicago", "Quad Cities" -- which is how
        # NWS lists it everywhere (weather.gov/nwr/states_dyn) and how it is known.
        # The feed's location field is where the transmitter stands and goes to the
        # notes; it is not always right (KWO39 "Chicago" is listed at "Wood Dale" with
        # the Willis Tower's coordinates), so it is kept beside the name, not instead
        # of it. A weather transmitter on a mountain this catalog already has keeps
        # the mountain's name, because that source outranks this one.
        station = tidy((t.get("sitename") or t.get("siteloc") or "").strip())
        name = tower[(round(float(lat), 3), round(float(lon), 3))]
        site = sites.add(name, float(lat), float(lon), st, manager="NOAA", source=title, priority=6)
        notes = []
        if norm_name(station) != norm_name(name):
            notes.append("station " + station)
        where = tidy((t.get("siteloc") or "").strip())
        if where and norm_name(where) != norm_name(name):
            notes.append("at " + where)
        wfo = (t.get("wfo") or "").split("|")[0].strip()
        if wfo:
            notes.append("WFO " + wfo)
        if (t.get("power") or "").strip():
            notes.append(t["power"].strip() + " W")
        status = (t.get("status") or "").strip().upper()
        if status and status != "NORMAL":
            notes.append(status.lower() + " as of " + today)
        counties = []
        for c in t.get("counties") or []:
            label = (c.get("county") or "").strip()
            if label and c.get("st") and c["st"] != st:
                label += " " + c["st"]
            if label and label not in counties:
                counties.append(label)
        if counties:
            notes.append("SAME: " + ", ".join(counties))
        callsign = (t.get("callsign") or "").strip().upper()
        # Where NWS describes this transmitter, with its coverage map; and where the
        # builder puts that map beside the catalog when it is asked to (--coverage).
        # Neither is shown by the plugin yet; they are here for it, and for anyone
        # else reading the catalog.
        ch = S(site=site, net=net, callsign=callsign,
               tx_tone=None, tx_tone_num=None, rx_tone=None, rx_tone_num=None,
               notes=" · ".join(notes), source=title, as_of=today)
        if callsign:
            ch["url"] = NWR_SITE_PAGE % callsign
            if args.coverage and (not coverage_states or st in coverage_states):
                ch["coverage"] = "coverage/%s.geojson" % callsign
                nwr_callsigns.append(callsign)
        channels.append(ch)
    if nwr_skipped:
        print("  %d NWR transmitters skipped: no position, frequency or state" % nwr_skipped)
    if args.coverage:
        write_coverage(nwr_callsigns, args.coverage, args.refresh)

    # ---- the operator's rows -------------------------------------------------------------
    # sites.csv beside this script, plus anything named with --rows. A row file may
    # live outside the repo: the Region 5 radio guide is marked CUI, so a catalog
    # built from it is never committed here and never published to the depot.
    #
    # Three passes, because a name can only be placed once something is on the map:
    # rows carrying coordinates first, then rows whose name is already in the GIS
    # layers, then the rest looked up in the USGS names database against the anchor
    # those two passes give each forest.
    row_files = [os.path.join(HERE, "sites.csv")] + list(args.rows or [])
    parsed = []
    for csv_path in row_files:
        if not os.path.isfile(csv_path):
            if csv_path != row_files[0]:
                raise SystemExit("no such row file: " + csv_path)
            continue
        label = os.path.basename(csv_path)
        with open(csv_path, newline="") as f:
            for r in csv.DictReader(l for l in f if not l.lstrip().startswith("#")):
                r = {k.strip(): (v or "").strip() for k, v in r.items() if k}
                if r.get("site"):
                    r["_label"] = label
                    r["_st"] = (r.get("state") or "").upper()
                    parsed.append(r)

    # A blank state used to be read as CA, which filed an Idaho row in California
    # and then read its tones through California's table. The state decides both,
    # so a row has to say it (takwerx/comms#2).
    stateless = ["  %s: %s (%s)" % (r["_label"], r["site"], r.get("net", ""))
                 for r in parsed if not re.fullmatch(r"[A-Z]{2}", r["_st"])]
    if stateless:
        raise SystemExit("%d rows with no two-letter state:\n%s"
                         % (len(stateless), "\n".join(stateless)))

    # A tone number is read through California's table on a California row and
    # refused everywhere else, loudly and before any row is placed: the docs have
    # always said tones are Hz, and a contributor transcribing a plan that prints
    # numbers -- most of them -- got a plausible wrong frequency and no error.
    bad_tones = []
    for r in parsed:
        for col in ("rx_tone", "tx_tone", "net_rx_tone", "net_tx_tone"):
            try:
                tone_value(r.get(col), numbered=r["_st"] == "CA")
            except ToneNumber as e:
                bad_tones.append("  %s: %s (%s) %s=%r" % (r["_label"], r["site"], r.get("net", ""), col, str(e)))
    if bad_tones:
        raise SystemExit(
            "%d tones written as numbers outside California:\n%s\n"
            "A tone number means a different frequency in each plan (Boise's Tone 9 is "
            "179.9, California's is 100.0), so outside California write the tone in Hz."
            % (len(bad_tones), "\n".join(bad_tones)))

    # What each source calls its sites, so a loose name match cannot merge two
    # places that source lists apart.
    for r in parsed:
        sites.lists(r.get("source") or r["_label"], [r["site"]])

    area_cache = {}

    def area_of(r):
        """The forest or park boundary a row names, fetched once."""
        area = (r.get("area") or "").strip()
        if not area:
            return None
        if area not in area_cache:
            area_cache[area] = area_bounds(area, args.refresh)
            if area_cache[area] is None:
                print("  no boundary for %s; falling back to the anchor" % area, file=sys.stderr)
        return area_cache[area]

    def anchor_key(r):
        """What a row belongs to: the net's first word, which is the forest or unit."""
        return (r["_st"], net_key(r.get("net", "")).split(" ")[0])

    placed = {}          # id(row) -> site
    anchor_pts = {}      # anchor_key -> [(lat, lon), ...]

    def remember(r, site):
        placed[id(r)] = site
        anchor_pts.setdefault(anchor_key(r), []).append((site["lat"], site["lon"]))

    for r in parsed:                                   # 1: explicit coordinates
        if r.get("lat") and r.get("lon"):
            remember(r, sites.add(r["site"], float(r["lat"]), float(r["lon"]), r["_st"],
                                  county=r.get("county", ""),
                                  elev_m=float(r["elev_m"]) if r.get("elev_m") else None,
                                  ant_m=float(r["ant_m"]) if r.get("ant_m") else None,
                                  manager=r.get("agency", ""), source=r["_label"], priority=0))

    for r in parsed:                                   # 2: a name the GIS layers know
        if id(r) in placed:
            continue
        site = sites.find(r["site"], r["_st"], area_of(r),
                          source=r.get("source") or r["_label"])
        if site is not None:
            remember(r, site)

    # 3a: a forest with nothing placed has no anchor. Bootstrap it on any of its own
    # sites whose name is unambiguous inside the boundary its row names.
    #
    # Inside a boundary, never the whole state. "The one place in the state by that
    # name" is the guess pass 4 below took out of the homeless rows after five wrong
    # in twenty, and here it was still being made for any row with no boundary. It
    # placed nothing in the California build of 2026-10-15, and out of state it
    # anchored WILDERNESS-RANCH, a subdivision in Boise County,
    # on Wilderness Peak at the other end of Idaho (takwerx/comms#2). A row with no
    # boundary waits for pass 4, which will place it by a site already on the map
    # or report it.
    for key in {anchor_key(r) for r in parsed} - set(anchor_pts):
        for r in parsed:
            if id(r) in placed or anchor_key(r) != key:
                continue
            bounds = area_of(r)
            if bounds is None:
                continue
            hit = gnis(r["site"], r["_st"], None, args.refresh, bounds=bounds)
            if hit is None:
                continue
            lat, lon, official, county, _ = hit
            site = sites.add(official or r["site"], lat, lon, r["_st"], county=county,
                             manager=r.get("agency", ""), source="USGS geographic names", priority=5)
            remember(r, site)
            print("  anchored %s on %s, the one place in %s by that name"
                  % (key[1], official, r["_st"]))
            break

    unplaced = []
    named = 0
    far = []
    homeless = []
    for r in parsed:                                   # 3b: the USGS names database
        if id(r) in placed:
            continue
        bounds = area_of(r)
        if bounds is None:
            # No boundary to check a name against, and a centroid is not enough: the
            # CAL FIRE command nets are statewide, and anchoring on their spread put
            # Boucher Mountain in Calaveras County when the sheet has it in San
            # Diego. A row like this attaches to a site another source already
            # placed, or it is reported. A repeater in the wrong county is worse
            # than a repeater missing.
            #
            # It waits until this pass is done before it gives up, though: the names
            # database is about to put a hundred more mountains on the map, and the
            # command sheets name plenty of them. Asking before that ran is why
            # Command 1's Pine Hill reached for Pine Mountain above Los Angeles when
            # Eldorado's own Pine Hill was one pass away.
            homeless.append(r)
            continue
        if (r.get("area") or "").startswith("CO:"):
            # A county is the whole constraint. Ranking candidates by distance from
            # the rest of the net would be meaningless here -- a command net is the
            # length of the state -- so this asks for the one place in the county by
            # that name, and takes nothing if there are two.
            anchor = None
        else:
            pts = anchor_pts.get(anchor_key(r)) or []
            if not pts:
                unplaced.append((r["_label"], r["site"], r.get("net", ""),
                                 "no site of this forest is placed, so nothing to anchor on"))
                continue
            anchor = (sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts))
        hit = gnis(r["site"], r["_st"], anchor, args.refresh, bounds=bounds)
        if hit is None:
            unplaced.append((r["_label"], r["site"], r.get("net", ""),
                             "the names database has no such place in %s"
                             % (r.get("area") or "range of the other sites")))
            continue
        lat, lon, official, county, d_km = hit
        site = sites.add(official or r["site"], lat, lon, r["_st"], county=county,
                         manager=r.get("agency", ""), source="USGS geographic names", priority=5)
        remember(r, site)
        named += 1
        if d_km > GNIS_REVIEW_KM and not bounds:
            far.append((r["site"], official, county, d_km, anchor_key(r)[1]))
    if named:
        print("USGS geographic names: placed %d rows the GIS layers did not have" % named)
        sources.append(S(id="gnis", title="USGS Geographic Names (GNIS)", url=GNIS, as_of=today,
                         kind="sites"))
    for r in homeless:                                 # 4: by name, with the map fuller
        site = sites.find(r["site"], r["_st"], None,
                          source=r.get("source") or r["_label"])
        # Looking the name up in the names database instead was tried and taken out.
        # The rule 3a bootstraps a forest on -- exactly one place in the state
        # answers to it -- is not safe with no boundary at all, because the site the
        # sheet means may simply not be in the database under the sheet's name, and
        # the one match offered is then somewhere else entirely. It put Command 1's
        # Soda Ridge in Plumas when the sheet has it in Siskiyou, Antelope Peak in
        # Alpine when the sheet has Siskiyou, and Boucher
        # Mountain in Calaveras when the sheet has San Diego -- five wrong out of
        # twenty. A county on the row is what these need, and the sheets print one.
        if site is not None:
            remember(r, site)
        else:
            unplaced.append((r["_label"], r["site"], r.get("net", ""),
                             "no site by this name is on the map, and the row names no "
                             "forest, park or county to look one up in"))

    if far:
        print("  %d landed more than %d km from the rest of their forest; check these by eye:"
              % (len(far), GNIS_REVIEW_KM), file=sys.stderr)
        for name, official, county, d_km, group in sorted(set(far), key=lambda t: -t[3]):
            print("    %-24s -> %s, %s County (%.0f km from %s)"
                  % (name, official, county, d_km, group), file=sys.stderr)

    n_rows = 0
    per_file = {}
    seen_channels = {}
    conflicts = []
    for r in parsed:                                   # every placed row becomes a channel
        site = placed.get(id(r))
        if site is None:
            continue
        if r.get("ant_m"):
            site["ant_m"] = float(r["ant_m"])
        if r.get("agency") and r["agency"] not in site["managers"]:
            site["managers"].append(r["agency"])
        net = net_key(r.get("net", ""))
        if not net:
            continue
        if net not in by_id:
            # A row file may carry no frequencies at all -- one source gives sites,
            # channels and tones and nothing else, by the operator's instruction. Such
            # a net exists for its name and its tone per site; the pane shows a tone on
            # a site either way.
            # The net's own tones, NOT this row's: a repeater net has one pair and a
            # different tone at every site, and the first site's tone is not the net's.
            by_id[net] = S(id=net, name=r.get("net_name") or r.get("net"),
                           agency=r.get("agency") or "Local", rx=r["rx"], tx=r["tx"],
                           rx_tone=tone_value(r.get("net_rx_tone")),
                           tx_tone=tone_value(r.get("net_tx_tone")) or net_tone_note(r),
                           band="N", power="", mode="A", config="", usage="",
                           remarks=r.get("net_name", ""), portable=False)
            nets.append(by_id[net])
        rxt = tone_value(r.get("rx_tone"))
        txt_ = tone_value(r.get("tx_tone"))
        # One site carries one net once, however many sources describe it. The first
        # row file named wins; a second source agreeing is silent and a second source
        # disagreeing about the tone is reported, because that is a fact one of them
        # has wrong and a person has to settle.
        key = (id(site), net)
        if key in seen_channels:
            first = seen_channels[key]
            if isinstance(txt_, float) and isinstance(first["tx_tone"], float) \
                    and abs(txt_ - first["tx_tone"]) > 0.05:
                conflicts.append((site["name"], net, first["source"], first["tx_tone"],
                                  r.get("source") or r["_label"], txt_))
            continue
        ch = S(site=site, net=net, callsign=r.get("callsign", ""),
               tx_tone=txt_ if isinstance(txt_, float) else None,
               tx_tone_num=tone_number(txt_, r["_st"]),
               rx_tone=rxt if isinstance(rxt, float) else None,
               rx_tone_num=tone_number(rxt, r["_st"]),
               notes=r.get("notes", ""), source=r.get("source") or r["_label"],
               as_of=r.get("as_of") or today)
        seen_channels[key] = ch
        channels.append(ch)
        n_rows += 1
        per_file[r["_label"]] = per_file.get(r["_label"], 0) + 1
    for label, n in sorted(per_file.items()):
        print("%s: %d net rows" % (label, n))
        sources.append(S(id=slug(label), title="Operator rows (" + label + ")", url="",
                         as_of=today, kind="sites+channels"))
    if conflicts:
        print("  %d site/net pairs where the sources disagree about the tone:" % len(conflicts),
              file=sys.stderr)
        for site, net, s1, t1, s2, t2 in sorted(set(conflicts)):
            print("    %-22s %-12s %s says %.1f, %s says %.1f"
                  % (site, net, s1, t1, s2, t2), file=sys.stderr)
    if unplaced:
        print("  %d rows could not be placed:" % len(unplaced), file=sys.stderr)
        for label, name, net, why in sorted(set(unplaced)):
            print("    %s: %s (%s) -- %s" % (label, name, net, why), file=sys.stderr)

    # ---- fill in county and elevation ----------------------------------------------------
    # One request per site per service, and the elevation service answers in seconds,
    # not milliseconds: a thousand weather-radio sites took two hours in a row. The
    # lookups are independent and each lands in its own cache file, so they are made
    # together first and the loop below reads them back from the cache.
    def warm(s):
        if not s["county"] or not s.get("st"):
            county_of(s["lat"], s["lon"], args.refresh)
        if s["elev_m"] is None:
            elevation_m(s["lat"], s["lon"], args.refresh)
    with concurrent.futures.ThreadPoolExecutor(max_workers=LOOKUP_THREADS) as pool:
        list(pool.map(warm, sites.sites))
    for s in sites.sites:
        if not s["county"] or not s.get("st"):
            county, fips = county_of(s["lat"], s["lon"])
            if county and not s["county"]:
                s["county"] = county
            if fips in STATE_FIPS and s["st"] != STATE_FIPS[fips]:
                s["st"] = STATE_FIPS[fips]
        if s["elev_m"] is None:
            s["elev_m"] = elevation_m(s["lat"], s["lon"])

    # ---- ids, agencies, output --------------------------------------------------------------
    # One site carries one net once, whatever mix of sources described it: the GIS
    # layers add channels directly and the row files add more, and Santiago Peak was
    # listing OES V4 twice because of it. First wins; a real disagreement about the
    # tone is reported rather than quietly dropped.
    deduped, seen = [], {}
    for ch in channels:
        key = (id(ch["site"]), ch["net"])
        if key in seen:
            a, b = seen[key].get("tx_tone"), ch.get("tx_tone")
            if isinstance(a, float) and isinstance(b, float) and abs(a - b) > 0.05:
                conflicts.append((ch["site"]["name"], ch["net"], seen[key]["source"], a,
                                  ch["source"], b))
            continue
        seen[key] = ch
        deduped.append(ch)
    if len(deduped) != len(channels):
        print("  %d duplicate site/net rows folded together" % (len(channels) - len(deduped)))
    channels = deduped

    ids = set()
    for s in sites.sites:
        base = s["st"].lower() + "-" + slug(s["name"])
        sid, k = base, 2
        while sid in ids:
            sid, k = "%s-%d" % (base, k), k + 1
        ids.add(sid)
        s["id"] = sid
    for c in channels:
        c["site"] = c["site"]["id"]
    site_nets = {}
    for c in channels:
        site_nets.setdefault(c["site"], []).append(c["net"])
    out_sites = []
    dropped = 0
    for s in sites.sites:
        # A site with no channel is not a repeater site, it is a place name. The USFS
        # special-uses layer lists every communications site permitted on forest land
        # -- Modjeska, Pleasants Peak and 148 others -- and says nothing about what is
        # on them. It earns its place by giving a name a coordinate so the call plans
        # can be placed against it, and that is all: an operator asking which repeater
        # to use is not served by a list of mountains that might have one.
        if not site_nets.get(s["id"]):
            dropped += 1
            continue
        agencies = []
        for m in s["managers"]:
            a = m.split(" · ")[0]
            if a not in agencies:
                agencies.append(a)
        for n in site_nets.get(s["id"], []):
            a = by_id[n]["agency"] if n in by_id else "Local"
            if a not in agencies:
                agencies.append(a)
        lat, lon = s["lat"], s["lon"]
        fix = SITE_FIXES.get(alias(s["name"]))
        if fix:
            # The elevation came from the old position, so it is dropped and looked
            # up again for the new one rather than quietly describing the wrong hill.
            moved = haversine(lat, lon, fix[0], fix[1])
            lat, lon = fix
            s["elev_m"] = elevation_m(lat, lon)
            print("  fixed %s: moved %.0f m" % (s["name"], moved))
        out_sites.append(S(id=s["id"], name=s["name"], st=s["st"], county=s["county"], lat=lat, lon=lon,
                           elev_m=s["elev_m"], ant_m=s["ant_m"], managers=s["managers"], agencies=agencies,
                           sources=s["sources"]))
    # What a site is called on screen. A source hangs its own disambiguator on a
    # name -- "Sierra Peak (Corona)", "Black Mtn (RVC)" -- and it is a nearby town or
    # a unit code rather than where the mountain is; Sierra Peak is not in Corona. So
    # the bare name is the label, and where two sites share one, the county tells
    # them apart, because that is a fact about the mountain: Strawberry Peak
    # (San Bernardino) and Strawberry Peak (Tuolumne).
    bare = {}
    for s in out_sites:
        s["label"] = spell_out(re.sub(r"\s*\([^)]*\)$", "", s["name"]).strip() or s["name"])
        # Group on the normalized form: one source writes Strawberry Pk and another
        # Strawberry Peak, and they are one name for the purpose of telling two
        # mountains apart. Within a state, because the pane filters by state and a
        # Springfield in Missouri says nothing about the one in Illinois.
        bare.setdefault((s["st"], norm_name(s["label"])), []).append(s)
    for _key, group in bare.items():
        if len(group) < 2:
            continue
        counties = [s["county"] for s in group]
        for s in group:
            label = s["label"]
            # The county only helps when it is known and not shared by the pair; if
            # two sites of one name sit in one county, the source's own words are all
            # there is to tell them apart.
            if s["county"] and counties.count(s["county"]) == 1:
                s["label"] = "%s (%s)" % (label, s["county"])
            elif s["name"] != label:
                s["label"] = s["name"]
    out_sites.sort(key=lambda s: (s["st"], s["label"].lower()))
    if dropped:
        print("  %d sites left out: a name and a coordinate, no channel on them" % dropped)
    # A net on no site does not belong in a catalog of sites: it cannot be gone to,
    # it cannot be checked for line of sight, and it has no tone that opens anything
    # here. It would only ever be a row that answers nothing.
    used = {c["net"] for c in channels}
    siteless = [n for n in nets if n["id"] not in used]
    if siteless:
        print("  %d nets dropped: on no site" % len(siteless))
    nets = [n for n in nets if n["id"] in used]
    for pn in PORTABLE_NETS:
        if pn["id"] not in used:
            nets.append(S(id=pn["id"], name=pn["name"], agency=pn["agency"], rx="", tx="",
                          rx_tone=None, tx_tone=None, band="N", power="L", mode="A",
                          config="Mobile-Portable", usage="", remarks=pn["name"], portable=True))
    print("  %d incident portables kept, flagged, never listed" % len(PORTABLE_NETS))
    catalog = S(format=FORMAT, generated=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                sources=sources, tones={str(k): v for k, v in TONES.items()}, nets=nets, sites=out_sites,
                channels=channels)
    print("catalog: %d nets, %d sites, %d channels -- every site with a net, and every net on a"
          " site bar the %d portables" % (len(nets), len(out_sites), len(channels), len(PORTABLE_NETS)))
    with_nets = len({c["site"] for c in channels})
    print("  sites carrying a net: %d; where-only: %d" % (with_nets, len(out_sites) - with_nets))
    for c in channels:
        if c["net"] not in by_id:
            raise SystemExit("channel on %s names net %r that does not exist" % (c["site"], c["net"]))
    for s in out_sites:
        if s["elev_m"] is None:
            print("  no elevation for %s" % s["name"], file=sys.stderr)
    return catalog


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", help="catalog.json to write")
    ap.add_argument("--upload", action="store_true", help="rclone the catalog to %s" % REMOTE)
    ap.add_argument("--dry-run", action="store_true", help="fetch and report, write nothing")
    ap.add_argument("--refresh", action="store_true", help="ignore the download cache")
    ap.add_argument("--rows", action="append", metavar="CSV",
                    help="another site/net row file, repeatable; may live outside the repo")
    ap.add_argument("--credit", metavar="NAME", default="",
                    help="replace the source named on every row-file channel with this, so a "
                         "catalog can be published without naming the books it was read from "
                         "(the rows themselves never belong in a public repo)")
    ap.add_argument("--site-fixes", metavar="CSV", default="",
                    help="coordinates corrected by hand, '<site>,<lat>,<lon>,<why>' per line "
                         "(default: comms-site-fixes.csv beside the first --rows file)")
    ap.add_argument("--same-site", metavar="TXT", default="",
                    help="names that are one site, '<name> = <name>' per line (default: "
                         "comms-site-aliases.txt beside the first --rows file)")
    ap.add_argument("--coverage", metavar="DIR", default="",
                    help="also write the NOAA Weather Radio coverage footprints, one GeoJSON per "
                         "callsign, to DIR (served beside the catalog as coverage/)")
    ap.add_argument("--coverage-states", metavar="ST,ST", default="",
                    help="only footprints for transmitters in these states (default: all)")
    args = ap.parse_args()
    if not args.out and not args.dry_run:
        ap.error("--out or --dry-run")
    load_same_site(args.same_site or (
        os.path.join(os.path.dirname(os.path.abspath(args.rows[0])), "comms-site-aliases.txt")
        if args.rows else ""))
    load_site_fixes(args.site_fixes or (
        os.path.join(os.path.dirname(os.path.abspath(args.rows[0])), "comms-site-fixes.csv")
        if args.rows else ""))
    catalog = build(args)
    if args.credit:
        credit_rows(catalog, args.credit)
    if args.dry_run:
        return
    with open(args.out, "w") as f:
        json.dump(catalog, f, separators=(",", ":"), ensure_ascii=False)
        f.write("\n")
    print("wrote %s (%d KB)" % (args.out, os.path.getsize(args.out) // 1024))
    if args.upload:
        if shutil.which("rclone") is None:
            raise SystemExit("rclone not found")
        subprocess.run(["rclone", "copyto", args.out, REMOTE + "/catalog.json"], check=True)
        print("uploaded to %s/catalog.json" % REMOTE)
        if args.coverage:
            subprocess.run(["rclone", "copy", args.coverage, REMOTE + "/coverage"], check=True)
            print("uploaded %s to %s/coverage" % (args.coverage, REMOTE))


if __name__ == "__main__":
    main()
