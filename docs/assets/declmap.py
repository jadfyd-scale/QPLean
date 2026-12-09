#!/usr/bin/env python3
"""Draws the declaration map, light and dark, as SVG.

    lake build
    lake env lean --run docs/assets/DeclMap.lean > docs/assets/declmap.json
    python3 docs/assets/declmap.py

Every dot is a Lean declaration. Rows are dependency depth, foundations at the top, results at the
bottom; columns are the parts of the library, in the colours of levels-*.svg. A line is a direct
use that no longer chain already implies (the transitive reduction), so each rule shows one line,
to `Norm`, rather than one to every type a Norm contains. The counters report every use.
"""

from __future__ import annotations

import collections
import glob
import json
import os
import re
import sys
from functools import lru_cache

from figures import AMBER, MONO, SLATE, TEAL, THEME, VIOLET, t

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

# column: (title, colour, width, module prefixes)
COLUMNS = [
    ("CORE TYPES", SLATE, 120, ("QPLean.Core.",)),
    ("TEXT & RULES", TEAL, 330, ("QPLean.Gen.",)),
    ("MODELS", AMBER, 210,
     ("QPLean.Semantics.Figures", "QPLean.Semantics.Calendar", "QPLean.Semantics.BondGap",
      "QPLean.Semantics.Bonds", "QPLean.Semantics.Fines", "QPLean.Semantics.Variations")),
    ("CHECKS & ANSWERS", VIOLET, 236,
     ("QPLean.Semantics.Boundaries", "QPLean.Semantics.Sweeps", "QPLean.Semantics.Partial",
      "QPLean.Eval.")),
]
GUTTER, GAP, TOP = 64, 12, 214


def column_of(module: str) -> int:
    for i, c in enumerate(COLUMNS):
        if module.startswith(c[3]):
            return i
    raise SystemExit(f"declmap.py: no column for {module}")


def norm_key(name: str):
    """Rules in the order the law reads: Law before Regulation, then article, then paragraph."""
    m = re.match(r"QP\.Gen\.n_(law|reg)_(\d+)(\w*?)_(def)?(\d+)$", name)
    return (0 if m[1] == "law" else 1, int(m[2]), m[3], int(m[5]) + (0 if m[4] else 100)) if m else (2,)


def analyse(by):
    sys.setrecursionlimit(10000)
    idx = {n: i for i, n in enumerate(by)}

    @lru_cache(None)
    def depth(n):
        u = by[n]["uses"]
        return 0 if not u else 1 + max(depth(v) for v in u)

    @lru_cache(None)
    def reach(n):  # bitset of everything n uses, directly or not
        r = 0
        for v in by[n]["uses"]:
            r |= (1 << idx[v]) | reach(v)
        return r

    edges = [(n, v) for n, d in by.items() for v in d["uses"]
             if not any(reach(w) >> idx[v] & 1 for w in d["uses"] if w != v)]
    return depth, edges


def layout(by, depth):
    D = max(depth(n) for n in by)
    cells = collections.defaultdict(list)
    for n, d in by.items():
        cells[(column_of(d["module"]), depth(n))].append(n)
    x0, x = [], GUTTER
    for c in COLUMNS:
        x0.append(x)
        x += c[2] + GAP

    def spacing(names):
        return 4.4 if len(names) > 200 else 7.5

    rows, y = [], TOP
    for d in range(D + 1):
        need = 0
        for col, c in enumerate(COLUMNS):
            names = cells.get((col, d), [])
            if names:
                s = spacing(names)
                per = int(c[2] // s)
                need = max(need, (-(-len(names) // per) - 1) * s)
        h = max(34, need + 24)
        rows.append((y, h))
        y += h

    pos = {}
    for d in range(D + 1):
        ry, rh = rows[d]
        for col, c in enumerate(COLUMNS):
            names = cells.get((col, d), [])
            if not names:
                continue
            if any(n.startswith("QP.Gen.n_") for n in names):
                names.sort(key=lambda n: (norm_key(n), n))
            else:  # barycentre of what each uses, already placed above
                def bary(n):
                    xs = [pos[v][0] for v in by[n]["uses"] if v in pos]
                    return (sum(xs) / len(xs) if xs else x0[col] + c[2] / 2, n)
                names.sort(key=bary)
            s = spacing(names)
            per = int(c[2] // s)
            block = (-(-len(names) // per) - 1) * s
            for i, n in enumerate(names):
                r, k = divmod(i, per)
                in_row = min(per, len(names) - r * per)
                pos[n] = (x0[col] + c[2] / 2 - (in_row - 1) * s / 2 + k * s, ry + rh / 2 - block / 2 + r * s)
    return pos, D, rows, x0, y


def source_lines() -> int:
    return sum(sum(1 for _ in open(p, encoding="utf-8"))
               for p in glob.glob(os.path.join(ROOT, "QPLean", "**", "*.lean"), recursive=True))


def declmap(mode: str, by) -> str:
    th = THEME[mode]
    depth, edges = analyse(by)
    pos, D, rows, x0, bottom = layout(by, depth)
    W, H = 1000, bottom + 10

    def ink(n):
        c = COLUMNS[column_of(by[n]["module"])][1]
        return c[1] if mode == "light" else c[2]

    lbl = 'letter-spacing="1"'
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" '
           f'aria-label="Lean declaration map of QPLean: {len(by)} declarations by dependency depth">',
           t(0, 22, "Qatar procurement law · a Lean declaration map", 17, th["muted"])]

    counters = [(f"{len(by):,}", "DECLARATIONS"),
                (f"{sum(d['kind'] == 'theorem' for d in by.values()):,}", "THEOREMS"),
                (f"{sum(len(d['uses']) for d in by.values()):,}", "DEPENDENCIES"),
                (f"{source_lines():,}", "SOURCE LINES"), (str(D), "MAX DEPTH")]
    for i, (num, label) in enumerate(counters):
        out.append(t(i * 190, 74, num, 30, th["fg"], 600))
        out.append(t(i * 190, 96, label, 11.5, th["muted"], 400, MONO, lbl))

    out.append(t(0, 144, "DEPENDENCY DEPTH ↓ · FOUNDATIONS TO RESULTS", 11.5, th["muted"], 400, MONO, lbl))
    for col, (title, c, w, _) in enumerate(COLUMNS):
        out.append(t(x0[col] + w / 2, 182, title, 11.5, c[0] if mode == "light" else c[2], 600, MONO,
                     f'text-anchor="middle" {lbl}'))
    for d, (ry, rh) in enumerate(rows):
        cy = ry + rh / 2
        out.append(f'<line x1="{GUTTER - 14}" x2="{W}" y1="{cy:.1f}" y2="{cy:.1f}" stroke="{th["line"]}" '
                   f'stroke-opacity="0.5" stroke-width="1"/>')
        out.append(t(GUTTER - 22, cy + 4, str(d), 11.5, th["muted"], 400, MONO, 'text-anchor="end"'))

    op = 0.14 if mode == "light" else 0.12
    rule = f' stroke-opacity="{op / 2.5:.3f}"'  # the 789 rules' lines would otherwise drown the rest
    out.append(f'<g stroke-width=".5" fill="none" stroke-opacity="{op}">')
    for a, b in edges:
        (x1, y1), (x2, y2) = pos[a], pos[b]
        my = (y1 + y2) / 2
        out.append(f'<path d="M{x1:.1f} {y1:.1f}C{x1:.1f} {my:.1f} {x2:.1f} {my:.1f} {x2:.1f} {y2:.1f}" '
                   f'stroke="{ink(a)}"{rule if "QP.Gen.n_" in a + b else ""}/>')
    out.append("</g>")
    out.append("<g>")
    for n, (x, y) in pos.items():
        r = 1.7 if by[n]["kind"] == "theorem" else 1.3
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{ink(n)}"><title>{n}</title></circle>')
    out.append("</g></svg>")
    return "\n".join(out)


if __name__ == "__main__":
    with open(os.path.join(HERE, "declmap.json"), encoding="utf-8") as f:
        by = {d["name"]: d for d in json.load(f)}
    for mode in THEME:
        path = os.path.join(HERE, f"declmap-{mode}.svg")
        with open(path, "w", encoding="utf-8") as f:
            f.write(declmap(mode, by) + "\n")
        print(path, f"{os.path.getsize(path) // 1024} KB")
