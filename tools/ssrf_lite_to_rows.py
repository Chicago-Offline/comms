#!/usr/bin/env python3
"""
Turn the SSRF-Lite reference library into a Comms row file.

SSRF-Lite (https://github.com/Chicago-Offline/ssrf-lite) describes RF systems from the
station's side: an rf_chain's tx is what the repeater radiates and its rx is what it
listens for. Comms rows are the mobile's view, so the two are swapped on the way
through, tones included: the tone the repeater listens for (ctcss_rx_hz) is the one
that opens it, which is Comms' tx_tone.

Only repeaters a handheld could key make the cut: a station with a located site, a
split tx/rx pair, in one of the services asked for. Simplex, remote receivers and
sites with no coordinates are skipped and counted.

The output is a generated file. Fix the data in SSRF-Lite and run this again rather
than editing the CSV.

Usage:
    ./ssrf_lite_to_rows.py --ssrf ../../ssrf-lite --out rows/ssrf-lite.csv
    ./ssrf_lite_to_rows.py --ssrf ../../ssrf-lite --services amateur,gmrs,public_safety_part90

Needs PyYAML (pip install pyyaml).
"""

import argparse
import collections
import csv
import datetime
import fnmatch
import glob
import os
import re
import sys

try:
    import yaml
except ImportError:
    raise SystemExit("ssrf_lite_to_rows.py needs PyYAML: pip install pyyaml")

HERE = os.path.dirname(os.path.abspath(__file__))

COLUMNS = ["site", "state", "county", "lat", "lon", "elev_m", "ant_m", "net", "net_name",
           "rx", "tx", "rx_tone", "tx_tone", "net_rx_tone", "net_tx_tone", "callsign",
           "agency", "area", "notes", "source", "as_of"]

# The agency bucket a service files under in the plugin's filter.
AGENCY = {
    "amateur": "Amateur",
    "gmrs": "GMRS",
    "public_safety_part90": "Public Safety",
    "business_itinerant_part90": "Business",
}

STATE_IN_NAME = re.compile(r"\b([A-Z]{2})\b(?=\s*(?:\(|-|–|$|,))")
NOT_A_STATE = {"TV", "RX", "TX", "US", "FM", "RF", "NF", "AM"}
APPROX = re.compile(r"\s*\((approx[^)]*)\)\s*$", re.I)
COUNTY_SUFFIX = re.compile(r",\s*[^,]+ County,\s*[A-Z]{2}(?=\s*(?:-|–|\(|$))")
STATE_SUFFIX = re.compile(r",\s*[A-Z]{2}(?=\s*(?:-|–|\(|$))")


def fmt(v):
    """A frequency or tone as the row file writes it: no trailing zeros, blank for None."""
    if v is None:
        return ""
    s = ("%.4f" % float(v)).rstrip("0").rstrip(".")
    return s


def site_name(raw):
    """
    'Sonoma Mountain, Sonoma County, CA (approx)' -> ('Sonoma Mountain', True), and
    'Downers Grove, IL - W9DUP Repeater Site' -> ('Downers Grove - W9DUP Repeater Site', False).

    Comms shows county and state on their own lines, so the name sheds them. The
    approx marker goes to notes rather than the name: it is a fact about the
    coordinates, and the name is what the people who use the site call it.
    """
    name = raw.strip()
    approx = bool(APPROX.search(name))
    name = APPROX.sub("", name)
    name = COUNTY_SUFFIX.sub("", name)
    name = STATE_SUFFIX.sub("", name)
    return re.sub(r"\s+", " ", name).strip(" -–"), approx


def state_of(path, loc_name):
    """
    Two letters: the location's own name first, then the folder the file sits in.

    The folder is the system's home, not every site's: the Chicago files list
    repeaters in Indiana and Wisconsin. The builder corrects the state from the
    coordinates when the county is left blank, so a wrong guess here is caught, but
    the row has to carry one or it is refused.
    """
    for m in STATE_IN_NAME.finditer(loc_name):
        if m.group(1) not in NOT_A_STATE:
            return m.group(1)
    parts = os.path.normpath(path).split(os.sep)
    if "systems" in parts:
        i = parts.index("systems")
        if len(parts) > i + 2 and re.fullmatch(r"[A-Z]{2}", parts[i + 2]):
            return parts[i + 2]
    return ""


def mode_notes(mode):
    """What a radio needs beyond a CTCSS tone: DCS, a colour code, a NAC, a RAN."""
    out = []
    t = (mode.get("type") or "FM").upper()
    if t == "DSTAR":
        t = "D-STAR"
    if t not in ("FM", "NFM"):
        out.append(t)
    if mode.get("dcs_rx_code"):
        out.append("DCS %s%s" % (mode["dcs_rx_code"], "" if mode.get("dcs_rx_polarity", "N") == "N" else " inverted"))
    if mode.get("color_code") is not None:
        cc = "CC %d" % mode["color_code"]
        if mode.get("timeslots"):
            cc += " TS " + "/".join(str(s) for s in mode["timeslots"])
        out.append(cc)
    nac = mode.get("nac_rx") or mode.get("nac")
    if nac is not None:
        out.append("NAC %03X" % nac)
    ran = mode.get("nxdn_ran_rx") or mode.get("nxdn_ran")
    if ran is not None:
        out.append("RAN %d" % ran)
    return out


def one_line(s):
    return re.sub(r"\s+", " ", (s or "").strip())


def fold_mixed_mode(rows):
    """
    One row per site and net, as the builder keeps one channel per site and net.

    A mixed-mode machine is two rf_chains in SSRF-Lite -- the FM side with its tone
    and the P25, C4FM or D-STAR side without -- and would be two rows here that the
    builder folds first-wins, which could drop the tone. The analog row is the base,
    because the tone is what Comms is for, and the digital side rides in its notes.
    """
    groups, order = {}, []
    for r in rows:
        key = (r["state"], r["site"], r["net"])
        if key not in groups:
            order.append(key)
        groups.setdefault(key, []).append(r)
    out = []
    for key in order:
        g = groups[key]
        base = next((r for r in g if r["tx_tone"]), g[0])
        notes = []
        for r in [base] + [r for r in g if r is not base]:
            for n in r["notes"].split(" · "):
                if n and n not in notes:
                    notes.append(n)
        base["notes"] = " · ".join(notes)
        base["as_of"] = max(r["as_of"] for r in g)
        out.append(base)
    return out


def convert(doc, path, services, skipped):
    """Every repeater row one SSRF-Lite document yields."""
    meta = doc.get("ssrf_lite") or {}
    srcs = meta.get("sources") or []
    src = srcs[0] if srcs else {}
    source = "SSRF-Lite" + (": " + src["name"] if src.get("name") else "")
    accessed = src.get("accessed") or ""

    orgs = {o["id"]: o for o in doc.get("organizations") or []}
    locs = {l["id"]: l for l in doc.get("locations") or []}
    stns = {s["id"]: s for s in doc.get("stations") or []}
    ants = {a["id"]: a for a in doc.get("antennas") or []}
    asgn_by_chain = {}
    for a in doc.get("assignments") or []:
        if a.get("rf_chain_id"):
            asgn_by_chain.setdefault(a["rf_chain_id"], []).append(a)

    rows = []
    for ch in doc.get("rf_chains") or []:
        stn = stns.get(ch.get("station_id"))
        if stn is None:
            continue
        asgns = asgn_by_chain.get(ch["id"], [])
        service = stn.get("service") or next((a.get("service") for a in asgns if a.get("service")), None)
        if service not in services:
            skipped["service"] += 1
            continue
        loc = locs.get(stn.get("location_id"))
        if loc is None or loc.get("lat") is None or loc.get("lon") is None:
            skipped["no coordinates"] += 1
            continue
        out_mhz = (ch.get("tx") or {}).get("freq_mhz")
        in_mhz = (ch.get("rx") or {}).get("freq_mhz")
        if not out_mhz or not in_mhz or abs(out_mhz - in_mhz) < 0.0005:
            skipped["simplex"] += 1
            continue
        usages = {a.get("usage") for a in asgns}
        if usages and "repeater" not in usages:
            skipped["not a repeater (%s)" % ", ".join(sorted(u for u in usages if u))] += 1
            continue

        mode = ch.get("mode") or {}
        org = orgs.get(stn.get("organization_id"), {})
        callsign = (stn.get("call_sign") or "").strip().upper()
        name, approx = site_name(loc["name"])
        state = state_of(path, loc["name"])
        if not state:
            skipped["no state"] += 1
            print("  no state for %s in %s" % (loc["name"], path), file=sys.stderr)
            continue

        # The net is the repeater: its callsign and output, which is also what a
        # linked system's second site shares, so the two fold into one net there.
        who = callsign or (asgns[0].get("short_name") if asgns and asgns[0].get("short_name") else "") \
            or re.sub(r"[^A-Z0-9]", "", (org.get("name") or "").upper())[:8]
        net = "%s %s" % (who, fmt(out_mhz))
        net_name = next((one_line(a.get("display_name") or a.get("channel_name")) for a in asgns
                         if a.get("display_name") or a.get("channel_name")), "")
        if not net_name:
            net_name = one_line("%s %s" % (org.get("name") or callsign, fmt(out_mhz)))

        notes = []
        if org.get("name") and org["name"] not in net_name:
            notes.append(org["name"])
        notes += mode_notes(mode)
        for a in asgns:
            if a.get("notes"):
                notes.append(one_line(a["notes"]))
        if mode.get("notes"):
            notes.append(one_line(mode["notes"]))
        if approx:
            notes.append("position approximate")

        ant = ants.get(ch.get("antenna_id"), {})
        dates = [accessed] + [v["date"] for v in (ch.get("verified"),) + tuple(a.get("verified") for a in asgns)
                              if v and v.get("date")]
        as_of = max(d for d in dates if d) if any(dates) else datetime.date.today().isoformat()

        rows.append({
            "site": name, "state": state, "county": "",
            "lat": "%.6f" % loc["lat"], "lon": "%.6f" % loc["lon"],
            "elev_m": "", "ant_m": fmt(ant.get("height_agl_m")) if ant.get("height_agl_m") else "",
            "net": net, "net_name": net_name,
            "rx": fmt(out_mhz), "tx": fmt(in_mhz),
            "rx_tone": fmt(mode.get("ctcss_tx_hz")), "tx_tone": fmt(mode.get("ctcss_rx_hz")),
            "net_rx_tone": "", "net_tx_tone": "",
            "callsign": callsign, "agency": AGENCY.get(service, service),
            "area": "", "notes": " · ".join(n for n in notes if n),
            "source": source + (" " + src["url"] if src.get("url") else ""),
            "as_of": as_of,
        })
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--ssrf", default=os.path.join(HERE, "..", "..", "ssrf-lite"),
                    help="the ssrf-lite checkout (default: ../../ssrf-lite beside this repo)")
    ap.add_argument("--out", default=os.path.join(HERE, "rows", "ssrf-lite.csv"),
                    help="row file to write (default: tools/rows/ssrf-lite.csv)")
    ap.add_argument("--services", default="amateur,gmrs",
                    help="SSRF-Lite service ids to keep, comma-separated (default: amateur,gmrs)")
    ap.add_argument("--exclude", action="append", default=[], metavar="GLOB",
                    help="skip files whose path under ssrf/systems matches, repeatable: a personal "
                         "channel plan written as stations is not a site")
    args = ap.parse_args()

    systems = os.path.join(args.ssrf, "ssrf", "systems")
    if not os.path.isdir(systems):
        raise SystemExit("no ssrf/systems under %s; point --ssrf at an ssrf-lite checkout" % args.ssrf)
    services = {s.strip() for s in args.services.split(",") if s.strip()}

    skipped = collections.Counter()
    rows = []
    files = sorted(glob.glob(os.path.join(systems, "**", "*.yml"), recursive=True)
                   + glob.glob(os.path.join(systems, "**", "*.yaml"), recursive=True))
    for path in files:
        rel = os.path.relpath(path, systems)
        if any(fnmatch.fnmatch(rel, g) or fnmatch.fnmatch(os.path.basename(rel), g) for g in args.exclude):
            skipped["excluded file"] += 1
            continue
        with open(path, encoding="utf-8") as f:
            doc = yaml.safe_load(f) or {}
        rows.extend(convert(doc, path, services, skipped))
    rows = fold_mixed_mode(rows)

    # The net-wide tone pair is the one every site on the net agrees on. A single
    # repeater is its own net and agrees with itself; a linked system whose sites
    # key on different tones has no net-wide pair, and the column says so by
    # staying blank.
    by_net = {}
    for r in rows:
        by_net.setdefault(r["net"], []).append(r)
    for net_rows in by_net.values():
        for col, net_col in (("rx_tone", "net_rx_tone"), ("tx_tone", "net_tx_tone")):
            tones = {r[col] for r in net_rows}
            if len(tones) == 1:
                for r in net_rows:
                    r[net_col] = r[col]

    rows.sort(key=lambda r: (r["state"], r["site"], r["net"]))
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", newline="", encoding="utf-8") as f:
        f.write("# GENERATED by tools/ssrf_lite_to_rows.py from SSRF-Lite "
                "(https://github.com/Chicago-Offline/ssrf-lite); do not edit, regenerate.\n")
        f.write("# Services: %s. Repeaters with coordinates only; see the script for the rules.\n"
                % ", ".join(sorted(services)))
        w = csv.DictWriter(f, fieldnames=COLUMNS)
        w.writeheader()
        w.writerows(rows)

    sites = {(r["state"], r["site"]) for r in rows}
    print("%s: %d rows, %d sites, %d nets from %d files"
          % (os.path.relpath(args.out), len(rows), len(sites), len(by_net), len(files)))
    for why, n in sorted(skipped.items()):
        print("  skipped %d: %s" % (n, why))


if __name__ == "__main__":
    main()
