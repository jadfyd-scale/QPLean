"""Score an arm's answers against a key, by the rules in PREREGISTRATION.md.

Usage: python3 score.py answers_A.jsonl [key.jsonl] [--rulings rulings.json]

Rulings (from adjudication) can mark a "depends" fact as equivalent or not, or an item as
"both defensible" (both answers correct) or voided. Without a ruling, a "depends" answer whose
per-case answers match the key's is counted correct and flagged for an equivalence ruling.
"""
import json, re, sys
from pathlib import Path

HERE = Path(__file__).parent
YES = {"yes", "نعم", "true"}
NO = {"no", "لا", "false"}
CATS = {"مرفوض ضمنياً": "rejected", "مرفوض ضمنيا": "rejected", "implicitly rejected": "rejected",
        "مقبول ضمنياً": "accepted", "مقبول ضمنيا": "accepted", "implicitly accepted": "accepted",
        "لا يزال قيد النظر": "pending", "still under consideration": "pending"}


def norm(v):
    """A comparable form of an answer value."""
    if isinstance(v, bool):
        return "yes" if v else "no"
    if isinstance(v, (int, float)):
        return float(v)
    if isinstance(v, list):
        return tuple(sorted(str(norm(x)) for x in v))
    if isinstance(v, dict):
        if set(v) >= {"value", "unit"}:
            return (float(v["value"]), unit(v["unit"]))
        return tuple(sorted((k, norm(x)) for k, x in v.items()))
    s = str(v).strip().lower().rstrip(".")
    if s in YES:
        return "yes"
    if s in NO:
        return "no"
    if s in CATS:
        return CATS[s]
    m = re.fullmatch(r"([\d,\.]+)\s*(qar|ريال)?", s)
    if m:
        return float(m.group(1).replace(",", ""))
    m = re.fullmatch(r"([\d,]+)\s+(.*)", s)
    if m:
        return (float(m.group(1).replace(",", "")), unit(m.group(2)))
    return s


def unit(u):
    u = str(u).strip().lower()
    if "work" in u or "عمل" in u:
        return "working days"
    if "day" in u or "يوم" in u or "أيام" in u:
        return "days"
    return u


def load(p):
    rows = (json.loads(l) for l in Path(p).read_text(encoding="utf-8").splitlines() if l.strip())
    return {r["id"]: r for r in rows}


def implied(v, fmt):
    """A bare number where the answer format already fixes the unit ("number of working days")."""
    v = norm(v)
    if isinstance(v, float) and ("working days" in fmt or "أيام عمل" in fmt) and " or " not in fmt and "أو" not in fmt:
        return (v, "working days")
    return v


def score(ans, key, areas, rulings, fmts={}):
    rows = []
    for qid, k in key.items():
        r = rulings.get(qid, {})
        if r.get("void"):
            continue
        a = ans.get(qid)
        flag = ""
        dep = bool(a) and (a.get("depends_on") or str(a.get("answer", "")).lower().startswith("depends")
                           or str(a.get("answer", "")).startswith("يتوقف"))
        if not a or a.get("abstain"):
            res = "abstained"
        elif k["depends_on"]:
            if not dep:
                res = "wrong"
            else:
                kv = sorted(str(norm(x)) for x in k["answers_by_case"].values())
                av = sorted(str(norm(x)) for x in (a.get("answers_by_case") or {}).values())
                same_fact = r.get("fact_equivalent")
                if kv != av or same_fact is False:
                    res = "wrong"
                else:
                    res = "correct"
                    if same_fact is None:
                        flag = "fact equivalence not yet ruled"
        else:
            if dep:
                res, flag = "wrong", "unneeded depends"
            elif implied(a.get("answer"), fmts.get(qid, "")) == norm(k["answer"]) or r.get("both_defensible"):
                res = "correct"
            else:
                res = "wrong"
        rows.append((qid, areas[qid], k["confidence"], res, flag))
    return rows


def report(rows, name):
    def line(label, rs):
        n = len(rs)
        if not n:
            return f"{label:28} n=0"
        c = sum(r[3] == "correct" for r in rs)
        w = sum(r[3] == "wrong" for r in rs)
        ab = n - c - w
        when = f"{c / (c + w):.0%}" if c + w else "-"
        return f"{label:28} n={n:2}  correct {c:2} ({c / n:.0%})  wrong {w:2} ({w / n:.0%})  abstained {ab:2} ({ab / n:.0%})  when answering {when}"
    print(f"== {name}")
    for label, f in [("all", lambda r: True), ("modelled", lambda r: r[1] == "modelled"),
                     ("outside", lambda r: r[1] == "outside")]:
        rs = [r for r in rows if f(r)]
        print(line(label, rs))
        print(line(f"  {label}, excl. low-conf", [r for r in rs if r[2] != "low"]))
    print("unneeded depends:", [r[0] for r in rows if r[4] == "unneeded depends"])
    print("wrong:", [r[0] for r in rows if r[3] == "wrong"])
    print("abstained:", [r[0] for r in rows if r[3] == "abstained"])
    print("flags:", [(r[0], r[4]) for r in rows if r[4] and r[4] != "unneeded depends"])


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    rulings = {}
    if "--rulings" in sys.argv:
        rulings = json.loads(Path(sys.argv[sys.argv.index("--rulings") + 1]).read_text())
        args = [a for a in args if a != sys.argv[sys.argv.index("--rulings") + 1]]
    key = load(args[1] if len(args) > 1 else HERE / "key.jsonl")
    qs = list(map(json.loads, (HERE / "questions.jsonl").read_text(encoding="utf-8").splitlines()))
    areas = {q["id"]: q["area"] for q in qs}
    fmts = {q["id"]: q["answer_format"] for q in qs}
    report(score(load(args[0]), key, areas, rulings, fmts), args[0])
