#!/usr/bin/env python3
"""What changed between two declaration maps, in a few lines of Markdown.

    git show HEAD:docs/assets/declmap.json > /tmp/old.json
    lake env lean --run docs/assets/DeclMap.lean > docs/assets/declmap.json
    python3 pipeline/declmap_diff.py /tmp/old.json docs/assets/declmap.json

Prints: declarations added and removed, by column of the map (docs/assets/declmap.py); law
theorems added and removed (as in docs/THEOREMS.md: a generated declaration among their
dependencies); rules that some theorem now reads by name, or no longer does; and theorems that
newly rest on no rule. Exit status is always 0: this is a report, not a gate.
"""
from __future__ import annotations

import collections
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "docs", "assets"))
from theorems import Library, load, rule_ids  # noqa: E402
from declmap import COLUMNS, column_of  # noqa: E402

LIMIT = 25  # names listed per line before "… and N more"


def names(xs) -> str:
    xs = sorted(xs)
    head = ", ".join(f"`{x.removeprefix('QP.')}`" for x in xs[:LIMIT])
    return head + (f", … and {len(xs) - LIMIT} more" if len(xs) > LIMIT else "")


def column(by: dict, n: str) -> str:
    try:
        return COLUMNS[column_of(by[n]["module"])][0].lower()
    except SystemExit:
        return by[n]["module"]


def summary(old: dict, new: dict) -> list[str]:
    A, B = Library(old), Library(new)
    out = ["### Declaration map: what changed", ""]
    added, removed = new.keys() - old.keys(), old.keys() - new.keys()
    out.append(f"- **Declarations**: {len(old):,} → {len(new):,} (+{len(added)}, −{len(removed)})")
    for label, xs, by in (("added", added, new), ("removed", removed, old)):
        if xs:
            per = collections.Counter(column(by, n) for n in xs)
            out.append(f"  - {label}: " + ", ".join(f"{k} {v}" for k, v in sorted(per.items())))

    def law(lib):
        return {n for n in lib.theorems() if lib.kind(n) == "law"}

    la, lb = law(A), law(B)
    out.append(f"- **Law theorems**: {len(la)} → {len(lb)}")
    if lb - la:
        out.append(f"  - added: {names(lb - la)}")
    if la - lb:
        out.append(f"  - removed: {names(la - lb)}")

    ids = rule_ids()

    def named(lib, ls):
        return set().union(*(lib.named_rules(n) for n in ls)) if ls else set()

    ra, rb = named(A, la), named(B, lb)
    out.append(f"- **Rules some theorem reads by name**: {len(ra)} → {len(rb)}")
    rid = lambda xs: sorted(ids.get(r, (0, r.removeprefix("QP.Gen.")))[1] for r in xs)  # noqa: E731
    if rb - ra:
        out.append("  - newly read: " + ", ".join(rid(rb - ra)))
    if ra - rb:
        out.append("  - no longer read: " + ", ".join(rid(ra - rb)))

    def ruleless(lib, by):
        # keyed by module and last name component, so a lemma moved into `Lemmas` is not new
        return {(by[n]["module"], n.rsplit(".", 1)[-1]): n for n in lib.theorems() if not lib.rules(n)}

    ra_, rb_ = ruleless(A, old), ruleless(B, new)
    fresh = [rb_[k] for k in rb_.keys() - ra_.keys()]
    helpers = [n for n in fresh if ".Lemmas." in n]
    others = [n for n in fresh if ".Lemmas." not in n]
    out.append(f"- **Theorems that newly rest on no rule**: {len(fresh)}"
               + (f" ({len(helpers)} in `Lemmas`)" if helpers else "")
               + (f": {names(others)}" if others else ""))
    unrooted = sorted(n for n in B.theorems() if B.kind(n) == "unrooted")
    if unrooted:
        out.append(f"- **Not in `Lemmas` and resting on no rule** (fails `theorems.py --check`): "
                   f"{names(unrooted)}")
    return out


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(__doc__.strip().splitlines()[0], file=sys.stderr)
        print("usage: declmap_diff.py OLD.json NEW.json", file=sys.stderr)
        return 2
    from pathlib import Path
    print("\n".join(summary(load(Path(argv[0])), load(Path(argv[1])))))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
