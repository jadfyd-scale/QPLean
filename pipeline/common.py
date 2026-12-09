"""Shared helpers for the law-first Lean pipeline: loading law/text.json, flattening it into
provisions, and turning Arabic text into normalised word tokens (the kernel reads word ids)."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]          # repo root
LAW = ROOT / "law"
LEAN = ROOT                                         # the Lake project is the repo root
GEN = LEAN / "QPLean" / "Gen"

# tanwin, harakat, shadda, sukun, dagger alef, tatweel
DIACRITICS = re.compile("[\u064B-\u0652\u0670\u0640]")
EDGE_PUNCT = ".,:;،؛()«»\"“”'[]{}!?-–—/…•*"


def norm_word(w: str) -> str:
    w = DIACRITICS.sub("", w)
    return w.strip(EDGE_PUNCT)


def tokens(text: str) -> list[tuple[str, int, int]]:
    """(normalised word, start char, end char) for each word of `text`; words that normalise to
    nothing (a lone dash or bracket) are dropped."""
    out = []
    for m in re.finditer(r"\S+", text or ""):
        w = norm_word(m.group(0))
        if w:
            out.append((w, m.start(), m.end()))
    return out


def lstr(s: str | None) -> str:
    s = s or ""
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ") + '"'


def load_text() -> dict:
    return json.loads((LAW / "text.json").read_text(encoding="utf-8"))


def flatten(text: dict) -> tuple[list[dict], list[dict]]:
    """Articles (with first/count/paras) and provisions, in document order."""
    arts, provs = [], []
    for ai, a in enumerate(text["articles"]):
        first = len(provs)
        for k, p in enumerate(a["paras"], 1):
            provs.append(dict(art=ai, slot=("para", k), ar=p["ar"], en=p.get("en", "") or ""))
            for it in p["items"]:
                provs.append(dict(art=ai, slot=("item", k, it["n"]), ar=it["ar"], en=it.get("en", "") or ""))
            for j, d in enumerate(p["defs"], 1):
                provs.append(dict(art=ai, slot=("defn", k, j), ar=d["ar"], en="", term=d["term"]))
        arts.append(dict(a, first=first, count=len(provs) - first, nparas=len(a["paras"])))
    return arts, provs


def slot_label(slot) -> str:
    if slot[0] == "para":
        return f"¶{slot[1]}"
    if slot[0] == "item":
        return f"¶{slot[1]}.{slot[2]}"
    return f"¶{slot[1]} def {slot[2]}"


def art_label(a: dict) -> str:
    doc = "Law" if a["doc"] == "law" else "Reg"
    part = " (issuance)" if a["part"] == "issuance" else ""
    bis = "" if not a["bis"] else (" bis" if a["bis"] == 1 else f" bis ({a['bis'] - 1})")
    return f"{doc} Art. {a['number']}{bis}{part}"
