#!/usr/bin/env python3
"""Draws the declaration map, light and dark, as SVG.

    lake build
    lake env lean --run docs/assets/DeclMap.lean > docs/assets/declmap.json
    python3 docs/assets/declmap.py

Every dot is a Lean declaration. Rows are dependency depth, foundations at the top, results at the
bottom; columns are the parts of the library, in the colours of levels-*.svg. In the text-and-rules
column three blocks stand out: the provisions (sky, the Text level), the rules below them and the
links between rules below those (teal, the Rules level), each in the order the law reads. A line is
a direct use that no longer chain already implies (the transitive reduction), so a rule shows a
line to `Norm` and to the provisions it quotes, rather than one to every type a Norm contains. The
counters report every use. LAW THEOREMS and RULES BY NAME are counted as in docs/THEOREMS.md
(pipeline/theorems.py): a law theorem has a generated declaration in its dependencies; a rule is
read by name when some theorem reaches it other than through the list of all rules or links.
"""

from __future__ import annotations

import collections
import glob
import json
import os
import re
import sys
from functools import lru_cache

from figures import AMBER, MONO, SKY, SLATE, TEAL, THEME, VIOLET, t

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "pipeline"))
from theorems import Library  # noqa: E402

# column: (title, colour, width, module prefixes)
COLUMNS = [
    ("CORE TYPES", SLATE, 120, ("QPLean.Core.",)),
    ("TEXT & RULES", TEAL, 330, ("QPLean.Gen.",)),
    ("MODELS", AMBER, 210,
     ("QPLean.Semantics.Figures", "QPLean.Semantics.Calendar", "QPLean.Semantics.BondGap",
      "QPLean.Semantics.Bonds", "QPLean.Semantics.Fines", "QPLean.Semantics.Variations")),
    ("CHECKS & ANSWERS", VIOLET, 236,
     ("QPLean.Semantics.Boundaries", "QPLean.Semantics.Sweeps", "QPLean.Semantics.Answer",
      "QPLean.Semantics.Partial", "QPLean.Semantics.Query", "QPLean.Eval.")),
]
GUTTER, GAP, TOP = 64, 12, 214
GEN = ("QP.Gen.p_", "QP.Gen.n_", "QP.Gen.e_")  # provisions, rules, links: one declaration each


def column_of(module: str) -> int:
    for i, c in enumerate(COLUMNS):
        if module.startswith(c[3]):
            return i
    raise SystemExit(f"declmap.py: no column for {module}")


def law_key(name: str):
    """Provisions and rules in the order the law reads: the Law (issuance articles first), then the
    Regulation; then article, *bis*, paragraph, item; definitions after the paragraph they sit in."""
    m = re.match(r"QP\.Gen\.[pn]_(lawiss|law|regiss|reg)_(\d+)(bis\d*)?_(.+)$", name)
    if not m:
        return (9,)
    doc = ["lawiss", "law", "regiss", "reg"].index(m[1])
    rest = tuple((1, int(x[3:])) if x.startswith("def") else (0, int(x)) if x.isdigit() else (2, 0)
                 for x in m[4].split("_"))
    return (doc, int(m[2]), m[3] or "", rest)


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


def spacing(names):
    return 4.4 if len(names) >= 200 else 7.5


def layout(by, depth):
    D = max(depth(n) for n in by)
    cells = collections.defaultdict(list)
    for n, d in by.items():
        cells[(column_of(d["module"]), depth(n))].append(n)
    x0, x = [], GUTTER
    for c in COLUMNS:
        x0.append(x)
        x += c[2] + GAP

    def parts(names):
        """A block of provisions, rules or links, and the few other declarations of its cell (the
        list of all rules, say), which go on a line of their own under the block."""
        big = [n for n in names if n.startswith(GEN)]
        if len(big) < 200:
            return names, []
        return big, [n for n in names if not n.startswith(GEN)]

    def extent(names, width):
        s = spacing(names)
        return (-(-len(names) // int(width // s)) - 1) * s

    SEP = 10  # between a block and the line under it

    rows, y = [], TOP
    for d in range(D + 1):
        need = 0
        for col, c in enumerate(COLUMNS):
            names = cells.get((col, d), [])
            if names:
                big, rest = parts(names)
                need = max(need, extent(big, c[2]) + (SEP + extent(rest, c[2]) if rest else 0))
        h = max(34, need + 24)
        rows.append((y, h))
        y += h

    pos = {}

    def place(names, col, top, order):
        c = COLUMNS[col]
        if order == "law":
            names.sort(key=lambda n: (law_key(n), n))
        else:  # barycentre of what each uses, already placed above
            def bary(n):
                xs = [pos[v][0] for v in by[n]["uses"] if v in pos]
                return (sum(xs) / len(xs) if xs else x0[col] + c[2] / 2, n)
            names.sort(key=bary)
        s = spacing(names)
        per = int(c[2] // s)
        nrows = -(-len(names) // per)
        if nrows == 1:
            for k, n in enumerate(names):
                pos[n] = (x0[col] + c[2] / 2 - (len(names) - 1) * s / 2 + k * s, top)
            return
        # a block of several rows fills column by column, so left to right follows the order
        ncols = -(-len(names) // nrows)
        for i, n in enumerate(names):
            k, r = divmod(i, nrows)
            pos[n] = (x0[col] + c[2] / 2 - (ncols - 1) * s / 2 + k * s, top + r * s)

    for d in range(D + 1):
        ry, rh = rows[d]
        for col, c in enumerate(COLUMNS):
            names = cells.get((col, d), [])
            if not names:
                continue
            big, rest = parts(names)
            h = extent(big, c[2]) + (SEP + extent(rest, c[2]) if rest else 0)
            top = ry + rh / 2 - h / 2
            law = any(n.startswith(("QP.Gen.p_", "QP.Gen.n_")) for n in big)
            place(big, col, top, "law" if law else "bary")
            if rest:
                place(rest, col, top + extent(big, c[2]) + SEP, "bary")
    return pos, D, rows, x0, y


def source_lines() -> int:
    return sum(sum(1 for _ in open(p, encoding="utf-8"))
               for p in glob.glob(os.path.join(ROOT, "QPLean", "**", "*.lean"), recursive=True))


def counts(by) -> list[tuple[str, str]]:
    lib = Library(by)
    ths = lib.theorems()
    law = [n for n in ths if lib.kind(n) == "law"]
    named = set().union(*(lib.named_rules(n) for n in law)) if law else set()
    return [(f"{len(by):,}", "DECLARATIONS"),
            (f"{len(ths):,}", "THEOREMS"),
            (f"{len(law):,}", "LAW THEOREMS"),
            (f"{len(named):,}", "RULES BY NAME"),
            (f"{sum(len(d['uses']) for d in by.values()):,}", "DEPENDENCIES"),
            (f"{source_lines():,}", "SOURCE LINES")]


def num(v: float) -> str:
    s = f"{v:.1f}"
    return s[:-2] if s.endswith(".0") else s


def declmap(mode: str, by, counters) -> str:
    th = THEME[mode]
    depth, edges = analyse(by)
    pos, D, rows, x0, bottom = layout(by, depth)
    W, H = 1000, bottom + 10

    def ink(n):
        c = SKY if n.startswith("QP.Gen.p_") else COLUMNS[column_of(by[n]["module"])][1]
        return c[1] if mode == "light" else c[2]

    lbl = 'letter-spacing="1"'
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" '
           f'aria-label="Lean declaration map of QPLean: {len(by)} declarations by dependency depth">',
           t(0, 22, "Qatar procurement law · a Lean declaration map", 17, th["muted"])]

    step = W / len(counters)
    for i, (value, label) in enumerate(counters):
        out.append(t(round(i * step), 74, value, 30, th["fg"], 600))
        out.append(t(round(i * step), 96, label, 11.5, th["muted"], 400, MONO, lbl))

    out.append(t(0, 144, f"DEPENDENCY DEPTH ↓ · FOUNDATIONS TO RESULTS · 0 TO {D}", 11.5, th["muted"], 400,
                 MONO, lbl))
    for col, (title, c, w, _) in enumerate(COLUMNS):
        out.append(t(x0[col] + w / 2, 182, title, 11.5, c[0] if mode == "light" else c[2], 600, MONO,
                     f'text-anchor="middle" {lbl}'))
    for d, (ry, rh) in enumerate(rows):
        cy = ry + rh / 2
        out.append(f'<line x1="{GUTTER - 14}" x2="{W}" y1="{cy:.1f}" y2="{cy:.1f}" stroke="{th["line"]}" '
                   f'stroke-opacity="0.5" stroke-width="1"/>')
        out.append(t(GUTTER - 22, cy + 4, str(d), 11.5, th["muted"], 400, MONO, 'text-anchor="end"'))

    # Lines, grouped by colour and strength. Every provision, rule and link uses its type and sits in
    # its list: those ~2,400 identical lines become one line per block. What is left between the
    # blocks (a rule to the provisions it quotes, a link to its two rules) is drawn faint, and a
    # model reading one rule by name keeps its own line.
    op = 0.14 if mode == "light" else 0.12
    groups = collections.defaultdict(list)
    bundles = set()
    block = lambda n: next((g for g in GEN if n.startswith(g)), None)
    for a, b in edges:
        ga, gb = block(a), block(b)
        other = b if ga and not gb else a if gb and not ga else None
        if other is not None and (column_of(by[other]["module"]) == 0 or other.startswith("QP.Gen.")):
            bundles.add((ga or gb, other, ga is None))
            continue
        groups[(ink(a), bool(ga or gb))].append((a, b))
    centre = {}
    for g in GEN:
        ps = [xy for n, xy in pos.items() if n.startswith(g)]
        if ps:
            centre[g] = (sum(x for x, _ in ps) / len(ps), sum(y for _, y in ps) / len(ps))
    for g, other, user_is_other in sorted(bundles):
        key = f"\0{g}"
        pos[key] = centre[g]
        groups[("bundle", ink(other) if user_is_other else ink(next(n for n in pos if n.startswith(g))))].append(
            (other, key) if user_is_other else (key, other))
    out.append('<g stroke-width=".5" fill="none">')
    for (colour, faint), es in sorted(groups.items(), key=lambda kv: (kv[0][0] != "bundle", not kv[0][1], str(kv[0][1]))):
        if colour == "bundle":
            colour, style = faint, f'stroke-opacity="{op * 2.5:.3f}" stroke-width="1.2"'
        else:
            style = f'stroke-opacity="{op / 6 if faint else op:.3f}"'
        out.append(f'<g stroke="{colour}" {style}>')
        for a, b in es:
            (x1, y1), (x2, y2) = pos[a], pos[b]
            my = num((y1 + y2) / 2)
            out.append(f'<path d="M{num(x1)} {num(y1)}C{num(x1)} {my} {num(x2)} {my} {num(x2)} {num(y2)}"/>')
        out.append("</g>")
    out.append("</g>")
    dots = collections.defaultdict(list)
    for n, (x, y) in pos.items():
        if n.startswith("\0"):  # a block's centre, where its bundled line ends
            continue
        dots[(ink(n), 1.7 if by[n]["kind"] == "theorem" else 1.3)].append((n, x, y))
    for (colour, r), ds in sorted(dots.items()):
        out.append(f'<g fill="{colour}">')
        for n, x, y in ds:
            out.append(f'<circle cx="{num(x)}" cy="{num(y)}" r="{r}"><title>{n}</title></circle>')
        out.append("</g>")
    out.append("</svg>")
    return "\n".join(out)


if __name__ == "__main__":
    with open(os.path.join(HERE, "declmap.json"), encoding="utf-8") as f:
        by = {d["name"]: d for d in json.load(f)}
    counters = counts(by)
    for mode in THEME:
        path = os.path.join(HERE, f"declmap-{mode}.svg")
        with open(path, "w", encoding="utf-8") as f:
            f.write(declmap(mode, by, counters) + "\n")
        print(path, f"{os.path.getsize(path) // 1024} KB")
