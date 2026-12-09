#!/usr/bin/env python3
"""Validate norm files without running Lean: quotes, schema, markers, coverage, figures.

    python3 pipeline/check_norms.py reg-081           # one file (law/norms/reg-081.json)
    python3 pipeline/check_norms.py                   # all files

The same checks run in Lean on `lake build` (Gen/Checks.lean: norm_spans, coverage, markers),
where they are kernel-proved. This script mirrors them so an encoder can iterate in seconds and
see the words at fault. It also runs the figure gate (pipeline/figures.py): every amount and
period with a figure must agree with the number, comparator and unit its quoted words state.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import LAW, flatten, load_text, slot_label, tokens  # noqa: E402
import figures as F  # noqa: E402
import norms as N  # noqa: E402

FITS = {
    "may": {"permission", "power", "exemption", "scope", "gate", "penalty", "definition"},
    "mayNot": {"prohibition", "exemption", "gate"},
    "must": {"duty", "penalty", "gate", "definition", "liability"},
}
EDGE_OF = {"exception": "exception", "subjectTo": "subjectTo", "withoutPrejudice": "withoutPrejudice",
           "notwithstanding": "notwithstanding", "unless": "unless"}


def rx(p):
    return re.compile(rf"^{p}$")


MAY, MUST, FORBID, NEG = rx(r"[وف]?(?:يجوز|جاز)"), rx(r"[وف]?(?:يجب|وجب|يتعين|يلتزم|تلتزم)"), rx(r"[وف]?(?:يحظر|يُحظر)"), rx(r"[وف]?لا")
ALA = rx(r"[وف]?ألا")
ISTITHNA, MA3, RAGHM, MA = rx(r"[وف]?ب?استثناء"), rx(r"[وف]?مع"), rx(r"[وب]?ب?الرغم"), rx(r"[وف]?ما")


def classify(prev, w, nxt):
    if MAY.match(w):
        return "mayNot" if NEG.match(prev) else "may"
    if MUST.match(w):
        return None if NEG.match(prev) else ("mayNot" if ALA.match(nxt) else "must")
    if FORBID.match(w):
        return "mayNot"
    if ISTITHNA.match(w) and nxt == "من":
        return "exception"
    if w == "مراعاة" and MA3.match(prev):
        return "subjectTo"
    if w == "الإخلال" and prev == "عدم":
        return "withoutPrejudice"
    if RAGHM.match(w):
        return "notwithstanding"
    if w == "لم" and MA.match(prev):
        return "unless"
    return None


def inside(sp, j, i):
    return sp[0] == j and sp[1] <= i < sp[1] + sp[2]


def check_file(path: Path, R, arts, provs, toks) -> int:
    doc = json.loads(path.read_text(encoding="utf-8"))
    key = doc["article"]
    if key not in R.art_pos:
        print(f"{path.name}: no article {key}")
        return 1
    # resolve via the real loader, on this file alone
    orig = N.LAW
    try:
        recs = []
        for n in doc["norms"]:
            try:
                tmp = {"article": key, "norms": [n]}
                recs += _load_one(tmp, R)
            except SystemExit as ex:
                print(f"{path.name} {n.get('id')}: {ex}")
                return 1
    finally:
        N.LAW = orig
    errors = 0
    ids = [n["id"] for n in doc["norms"]]
    for d in {i for i in ids if ids.count(i) > 1}:
        print(f"  duplicate id {d}")
        errors += 1
    for n in doc["norms"]:
        if not n["id"].startswith(key + "."):
            print(f"  id {n['id']} should start with {key}.")
            errors += 1
    a = arts[R.art_pos[key]]
    for j in range(a["first"], a["first"] + a["count"]):
        ws = [w for w, _, _ in toks[j]]
        if ws and not any(any(sp[0] == j for sp in all_spans(r)) for r in recs):
            print(f"  not quoted by any norm: [{slot_label(provs[j]['slot'])}] {provs[j]['ar'][:90]}")
            errors += 1
        for i, w in enumerate(ws):
            m = classify(ws[i - 1] if i else "", w, ws[i + 1] if i + 1 < len(ws) else "")
            if not m:
                continue
            ok = any((inside(r["span"], j, i) and r["kind"] in FITS.get(m, set())) or
                     any(inside(e["span"], j, i) and EDGE_OF.get(m) == e["kind"] for e in r["edges"]) for r in recs)
            if not ok:
                ctx = " ".join(ws[max(0, i - 3):i + 4])
                need = f"a norm of kind {sorted(FITS[m])} quoting it" if m in FITS else f"an edge of kind {m} quoting it"
                print(f"  marker «{w}» ({m}) in [{slot_label(provs[j]['slot'])}] not accounted for: …{ctx}… needs {need}")
                errors += 1
    # edge targets
    for n in doc["norms"]:
        for e in n.get("edges", []):
            t = e["target"]
            if t != "words" and t not in R.art_pos and not re.fullmatch(r"(law|reg)(iss)?-\d+(bis\d*)?\.\w+", t):
                print(f"  {n['id']}: edge target {t!r} is not a norm id, an article key, or 'words'")
                errors += 1
    print(f"{path.name}: {len(recs)} norms, " + ("OK" if not errors else f"{errors} problem(s)"))
    return errors


def all_spans(r):
    return [r["span"], *r["conditions"], *(s["span"] for s in r["steps"]), *(p["span"] for p in r["periods"]),
            *(m["span"] for m in r["amounts"]), *(e["span"] for e in r["edges"]),
            *(v["span"] for v in r.get("votes", []))]


def _load_one(doc, R):
    import tempfile
    import os
    with tempfile.TemporaryDirectory() as d:
        nd = Path(d) / "norms"
        nd.mkdir()
        (nd / "x.json").write_text(json.dumps(doc, ensure_ascii=False), encoding="utf-8")
        N.LAW = Path(d)
        return N.load_files(R)


def main(argv):
    arts, provs = flatten(load_text())
    toks = [tokens(p["ar"]) for p in provs]
    R = N.Resolver(arts, provs, toks)
    files = [LAW / "norms" / (a if a.endswith(".json") else a + ".json") for a in argv] or sorted((LAW / "norms").glob("*.json"))
    bad = sum(check_file(f, R, arts, provs, toks) for f in files)
    bad += F.run(R, F.load_docs(files), everything=F.load_docs())
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main(sys.argv[1:])
