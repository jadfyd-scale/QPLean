#!/usr/bin/env python3
"""Draws the README figures, light and dark, as SVG.

    python3 docs/assets/figures.py

Writes levels-{light,dark}.svg and stats-{light,dark}.svg next to this file. One colour per
level, used the same way in both figures. Text does not wrap in SVG: keep strings short.
"""

from __future__ import annotations

import os
from xml.sax.saxutils import escape

HERE = os.path.dirname(os.path.abspath(__file__))

SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', Helvetica, Arial, sans-serif"
MONO = "ui-monospace, SFMono-Regular, Menlo, Consolas, monospace"
ARAB = "'Geeza Pro', 'Noto Naskh Arabic', 'Segoe UI', Tahoma, sans-serif"

# level colour: (title on light, fill, title on dark)
SLATE = ("#334155", "#475569", "#a3b1c6")
SKY = ("#0369a1", "#0284c7", "#4cc3f7")
TEAL = ("#0f766e", "#0d9488", "#3fd9c4")
AMBER = ("#b45309", "#d97706", "#fbbf24")
VIOLET = ("#6d28d9", "#7c3aed", "#b09cfb")

THEME = {
    "light": dict(fg="#1f2328", muted="#59636e", tint=0.08, panel="#ffffff", panel_op=0.8, line="#d1d9e0"),
    "dark": dict(fg="#e6edf3", muted="#9198a1", tint=0.16, panel="#0d1117", panel_op=0.55, line="#3d444d"),
}

LEVELS = [
    dict(n=0, name="Sources", c=SLATE,
         what="The four official PDFs. The Arabic is the law.",
         check="Ground truth: nothing to check",
         ex="تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) … موافقة الوزير", ex_ar=True,
         note="Reg Art. 81 ¶1.4: over QAR 50M needs the Minister"),
    dict(n=1, name="Text", c=SKY,
         what="161 articles cut into 567 provisions, every word numbered.",
         check="Checks: no article missing, every reference resolves",
         ex="provision 463 · words 40–48",
         note="the exact words, addressed by number"),
    dict(n=2, name="Rules", c=TEAL,
         what="789 rules: who must or may do what, when, how much.",
         check="Checks: every quote is in the law, every sentence covered",
         ex="reg-81.2 · duty · Minister · > QAR 50,000,000",
         note="a record that quotes the Arabic it rests on"),
    dict(n=3, name="Models", c=AMBER,
         what="Programs that apply the rules: bonds, fines, deadlines.",
         check="Checks: every figure is read from a rule, never typed in",
         ex="approvals(contract, changes) → Head + Minister",
         note="reads 50,000,000 from rule reg-81.2"),
    dict(n=4, name="Theorems", c=VIOLET,
         what="Claims about the levels above, proved by Lean's kernel.",
         check="Checks: every proof, step by step, with no sorry",
         ex="theorem no_netting",
         note="+30M, −10M, +25M: net 45M, still needs the Minister"),
]

# The only motion: a dot that runs down the connector, PDF to proof. Every frame shows the whole
# figure, so a still capture or a viewer without animation loses nothing.
def anim(dist: float) -> str:
    return f"""
  .dot {{ animation: run 4.5s cubic-bezier(.45,0,.55,1) infinite; }}
  @keyframes run {{ 0% {{ transform: translateY(0); opacity: 0; }} 8% {{ opacity: 1; }}
                    86% {{ transform: translateY({dist:.0f}px); opacity: 1; }}
                    100% {{ transform: translateY({dist:.0f}px); opacity: 0; }} }}
  @media (prefers-reduced-motion: reduce) {{ .dot {{ display: none; }} }}
"""


def t(x, y, s, size, fill, weight=400, family=SANS, extra=""):
    return (f'<text x="{x}" y="{y}" font-family="{family}" font-size="{size}" '
            f'font-weight="{weight}" fill="{fill}" {extra}>{escape(s)}</text>')


def levels(mode: str) -> str:
    th = THEME[mode]
    W, top, h, gap = 1000, 40, 100, 12
    H = top + len(LEVELS) * (h + gap) - gap
    px = 540  # left edge of the example panel
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
           f"<style>{anim((len(LEVELS) - 1) * (h + gap))}</style>",
           t(84, 22, "LEVEL", 12, th["muted"], 600, extra='letter-spacing="1.2"'),
           t(px, 22, "ONE SENTENCE OF THE LAW, FROM PDF TO PROOF", 12, th["muted"], 600, extra='letter-spacing="1.2"')]
    # connector through the badges
    y0, y1 = top + h / 2, top + (len(LEVELS) - 1) * (h + gap) + h / 2
    out.append(f'<line x1="44" y1="{y0}" x2="44" y2="{y1}" stroke="{th["line"]}" stroke-width="2"/>')
    for i, L in enumerate(LEVELS):
        light, fill, dark = L["c"]
        title = light if mode == "light" else dark
        y = top + i * (h + gap)
        g = ["<g>",
             f'<rect x="0" y="{y}" width="{W}" height="{h}" rx="16" fill="{fill}" fill-opacity="{th["tint"]}"/>',
             t(84, y + 32, L["name"], 18, title, 700),
             t(84, y + 56, L["what"], 14.5, th["fg"]),
             t(84, y + 80, L["check"], 12.5, th["muted"]),
             f'<rect x="{px}" y="{y + 14}" width="{W - px - 16}" height="{h - 28}" rx="10" '
             f'fill="{th["panel"]}" fill-opacity="{th["panel_op"]}" stroke="{fill}" stroke-opacity="0.35"/>']
        if L.get("ex_ar"):
            g.append(t(W - 34, y + 45, L["ex"], 17, th["fg"], 500, ARAB, 'direction="rtl" text-anchor="start"'))
        else:
            g.append(t(px + 18, y + 44, L["ex"], 13.5, th["fg"], 500, MONO))
        g.append(t(px + 18 if not L.get("ex_ar") else W - 34, y + 68, L["note"], 12.5, th["muted"],
                   extra='text-anchor="end"' if L.get("ex_ar") else ""))
        g.append("</g>")
        out += g
    # the travelling dot sits above the rows and below the badges
    out.append(f'<circle class="dot" cx="44" cy="{y0}" r="5" fill="{th["fg"]}" fill-opacity="0.55"/>')
    for i, L in enumerate(LEVELS):
        fill = L["c"][1]
        y = top + i * (h + gap)
        out += [f'<circle cx="44" cy="{y + h / 2}" r="19" fill="{fill}"/>',
                t(44, y + h / 2 + 6, str(L["n"]), 17, "#ffffff", 700, extra='text-anchor="middle"')]
    out.append("</svg>")
    return "\n".join(out)


STATS = [
    ("161", "articles", "the whole Law and Regulation", SKY),
    ("789", "rules", "each quoting the Arabic", TEAL),
    ("100%", "of sentences", "covered by a rule", TEAL),
    ("0", "sorry", "every claim is proved", VIOLET),
]


def stats(mode: str) -> str:
    th = THEME[mode]
    W, H, gap = 1000, 116, 14
    w = (W - gap * (len(STATS) - 1)) / len(STATS)
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
           ]
    for i, (num, unit, sub, c) in enumerate(STATS):
        light, fill, dark = c
        x = i * (w + gap)
        out += ["<g>",
                f'<rect x="{x}" y="0" width="{w}" height="{H}" rx="16" fill="{fill}" fill-opacity="{th["tint"]}"/>',
                f'<text x="{x + 22}" y="56" font-family="{SANS}">'
                f'<tspan font-size="40" font-weight="700" fill="{light if mode == "light" else dark}">{num}</tspan>'
                f'<tspan dx="8" font-size="16" font-weight="600" fill="{th["fg"]}">{escape(unit)}</tspan></text>',
                t(x + 22, 88, sub, 13, th["muted"]),
                "</g>"]
    out.append("</svg>")
    return "\n".join(out)


if __name__ == "__main__":
    for mode in THEME:
        for name, fn in (("levels", levels), ("stats", stats)):
            path = os.path.join(HERE, f"{name}-{mode}.svg")
            with open(path, "w", encoding="utf-8") as f:
                f.write(fn(mode) + "\n")
            print(path)
