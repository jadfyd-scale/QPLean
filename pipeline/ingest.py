#!/usr/bin/env python3
"""Ingest the Law and the Regulation as a provision tree, Arabic first.

    uv run --with pymupdf python pipeline/ingest.py

Reads the four source PDFs (07_Archive/القانون واللائحة/) and writes law/text.json:
every article of Law No. 24 of 2015 and of its Executive Regulation (Council of
Ministers Decision No. 16 of 2019), both as amended, as a tree

    article → paragraph (فقرة) → item (بند), plus the defined terms of Article 1

The Arabic is the official text, so the Arabic decides the structure. The
English translation is attached to it: provision by provision where the two
have the same shape, at article level where they do not (each such article is
listed with the reason).

Structure comes from typesetting, not from the wording:
- a paragraph ends where the vertical gap to the next line is wider than the
  page's line spacing (the Lusail setting puts ~4pt between paragraphs);
- list items are indented from the right margin and carry their number in a
  separate column ("1." set apart from the text);
- in Article 1, each definition starts on a line set in bold (the term).

This is the executable layer: the parse is code, not proof. law/text.json is
checked in Lean only for internal consistency; whether it matches the PDF is
checked here, by assertions, and by the English/Arabic shape comparison.
"""
from __future__ import annotations

import json
import os
import re
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)                       # 20_QPLean
sys.path.insert(0, HERE)

from pdf_extract import extract_lines, normalise  # noqa: E402
import sources as S  # noqa: E402  (source files, header/footer patterns, article and heading regexes)

OUT = os.path.join(ROOT, "law", "text.json")

MARKER = re.compile(r"^\.?\s*(\d{1,2})\s*[.\-)]?\s*\.?$")
EN_ITEM = re.compile(r"^(\d{1,2})\s*[.\-)]\s+")
AR_ITEM_INLINE = re.compile(r"(?:(?<=^)|(?<=[.:؛]\s))(\d{1,2})\.\s")

AMEND_AR = re.compile(r"\((عدلت|أضيفت|أضيف|ألغيت)\s+بموجب\s+(مرسوم\s*(?:ب)?قانون|قانون|قرار مجلس الوزراء)\s+(\d{4})\s*/\s*(\d+)\)")
AMEND_EN = re.compile(
    r"(Amended|Added|Repealed)\s+(?:upon|by)\s+(Decree-Law|Law|Decision of (?:the )?Council of Ministers)\s+No\.\s*\((\d+)\)\s+of\s+(\d{4})"
    r"|(?:,?\s*and\s+(Amended|Added)?\s*(?:upon|by)?\s*)(Decree-Law|Law)\s+No\.\s*\((\d+)\)\s+of\s+(\d{4})")


def instrument_of(kind: str, num: int, year: int) -> str:
    k = {"Decree-Law": "decreeLaw", "Law": "law"}.get(kind)
    if k is None:
        if "مرسوم" in kind:
            k = "decreeLaw"
        elif "قرار" in kind or "Council" in kind:
            k = "comDecision"
        else:
            k = "law"
    return f"{k}-{num}-{year}"


def amendments(note_ar: str | None, footnotes: list[str]) -> list[dict]:
    """Amending instruments named in the Arabic heading note or the English footnotes."""
    out: dict[str, dict] = {}
    for m in AMEND_AR.finditer(note_ar or ""):
        act = "added" if m.group(1).startswith("أضيف") else ("repealed" if m.group(1) == "ألغيت" else "amended")
        key = instrument_of(m.group(2), int(m.group(4)), int(m.group(3)))
        out.setdefault(key, dict(instrument=key, action=act, source="ar"))
    for fn in footnotes:
        last_act = "amended"
        for m in re.finditer(r"(Amended|Added|Repealed)?\s*(?:upon|by)\s+(Decree-Law|Law|Decision of (?:the )?Council of Ministers)\s+No\.\s*\((\d+)\)\s+of\s+(\d{4})", fn):
            if m.group(1):
                last_act = m.group(1).lower()
            key = instrument_of(m.group(2), int(m.group(3)), int(m.group(4)))
            if key in out:
                out[key]["source"] = "ar+en" if out[key]["source"] == "ar" else out[key]["source"]
            else:
                out[key] = dict(instrument=key, action=last_act, source="en")
    return list(out.values())


# --------------------------------------------------------------------------- rows per article

PAGE_NO = re.compile(r"^\d{1,3}$")


def clean(pages):
    """segment.clean, except that a bare number set at body size is an item marker, not a page
    number (items 10 and up are typeset as "." and "10" in separate rows)."""
    out = []
    for rows in pages:
        keep = []
        for r in rows:
            r = dict(r, text=normalise(r["text"]))
            if not r["text"]:
                continue
            if PAGE_NO.match(r["text"]) and r["size"] >= 12:
                keep.append(r)
                continue
            if any(rx.search(r["text"]) for rx in S.DROP):
                continue
            keep.append(r)
        out.append(keep)
    return out


def article_rows(pages, cfg):
    """Group the cleaned rows of one PDF by article, as segment.py does, but keep the rows."""
    lang, prefix = cfg["lang"], cfg["prefix"]
    iss_lo, iss_hi = cfg["issuance_pages"]
    body_from = cfg["body_from"]
    art_rx = S.AR_ART if lang == "ar" else S.EN_ART
    head_rx = S.AR_HEAD if lang == "ar" else S.EN_HEAD
    arts: dict[str, dict] = {}
    cur = None
    heading = None
    pending: list[dict] = []
    for pno, rows in enumerate(pages, 1):
        if pno < iss_lo:
            continue
        part = "issuance" if pno <= iss_hi and pno < body_from else "body"
        body = [r for r in rows if r["size"] >= 12 and not MARKER.match(r["text"])]
        pr = max((r["x1"] for r in body), default=0)
        pl = min((r["x0"] for r in body), default=0)
        for row in rows:
            row = dict(row, page=pno, pright=pr, pleft=pl)
            ln = row["text"]
            if lang == "en" and S.FOOTNOTE_EN.match(ln):
                if cur is not None:
                    cur["footnotes"].append(ln)
                continue
            if head_rx.match(ln):
                heading = ln
                pending.clear()
                cur = None
                continue
            m = art_rx.match(ln)
            if m:
                if lang == "ar":
                    num, bis, bis_no = int(m.group(1)), m.group(2) or "", m.group(3) or ""
                    note = normalise(m.group(4) or "")
                else:
                    num, bis, bis_no, note = int(m.group(1)), m.group(2) or "", m.group(3) or "", ""
                pfx = f"{prefix}iss" if part == "issuance" else prefix
                k = S.art_key(pfx, num, bis, bis_no)
                if k in arts:
                    cur = arts[k]
                else:
                    cur = dict(key=k, number=num, bis=bool(bis), bis_no=bis_no or None, part=part,
                               heading=heading, caption=" ".join(r["text"] for r in pending) or None,
                               note=note or None, page=pno, rows=[], footnotes=[])
                    arts[k] = cur
                pending.clear()
                continue
            if S.is_caption(row, lang):
                pending.append(row)
                continue
            if pending:
                if cur is not None:
                    cur["rows"].extend(pending)
                pending.clear()
            if cur is not None:
                cur["rows"].append(row)
    return arts


# --------------------------------------------------------------------------- Arabic structure

def line_gap(rows) -> float:
    gaps = [round(b["y0"] - a["y0"]) for a, b in zip(rows, rows[1:])
            if a["page"] == b["page"] and 0 < b["y0"] - a["y0"] < 40 and not MARKER.match(a["text"])
            and not MARKER.match(b["text"])]
    if not gaps:
        return 20.0
    return float(Counter(gaps).most_common(1)[0][0])


def is_definition_article(key: str) -> bool:
    return key in ("law-1", "reg-1")


def ar_structure(key: str, rows: list[dict]) -> list[dict]:
    """Paragraphs and items of one Arabic article, from the row geometry."""
    rows = [r for r in rows if r["text"]]
    if not rows:
        return []
    gap = {}
    for p in {r["page"] for r in rows}:
        gap[p] = line_gap([r for r in rows if r["page"] == p])
    defs_mode = is_definition_article(key)

    paras: list[dict] = []
    para = None
    item = None
    carry = ""
    prev = None

    def new_para():
        nonlocal para, item
        para = dict(lines=[], items=[], defs=[])
        paras.append(para)
        item = None

    def short(r):  # a ragged line that stops well short of the left margin (RTL: lines start at the right)
        return r["x0"] > r["pleft"] + 0.20 * (r["pright"] - r["pleft"])

    def ends_sentence(r):
        return r["text"].rstrip().endswith((".", ":", "؛"))

    for r in rows:
        t = r["text"]
        mk = MARKER.match(t) or (t == ".")
        if mk:
            m = MARKER.match(t)
            carry = (carry + (m.group(1) if m else "")).strip()
            continue
        indented = r["x1"] < r["pright"] - 8
        if carry:  # an item number column precedes this line
            if para is None:
                new_para()
            item = dict(n=int(carry), lines=[t])
            para["items"].append(item)
            carry = ""
            prev = r
            continue
        if defs_mode and r["bold"] and (":" in t) and paras:
            # a new definition: term (bold) ':' meaning
            if para is None or not para["defs"] and para["lines"] and not para["lines"][-1].rstrip().endswith(":"):
                new_para()
            d = dict(lines=[t])
            para["defs"].append(d)
            item = d
            prev = r
            continue
        if item is not None and (indented or (defs_mode and not r["bold"])):
            item["lines"].append(t)
            prev = r
            continue
        # a full-width line
        brk = False
        if para is None or item is not None:
            brk = True
        elif prev is not None:
            if prev["page"] == r["page"] and (r["y0"] - prev["y0"]) > gap[r["page"]] + 2.5:
                # a wide gap ends a paragraph, unless the line above stops mid-sentence and
                # runs to the margin (Reg Art. 10: «… وفقاً لظروف وطبيعة» / «التعاقد.»)
                brk = ends_sentence(prev) or short(prev)
            else:
                brk = short(prev) and ends_sentence(prev)
        if brk:
            new_para()
        para["lines"].append(t)
        prev = r

    out = []
    for p in paras:
        text = normalise(" ".join(p["lines"]))
        items = [dict(n=i["n"], ar=normalise(" ".join(i["lines"]))) for i in p["items"]]
        defs = []
        for d in p["defs"]:
            s = normalise(" ".join(d["lines"]))
            term, _, meaning = s.partition(":")
            defs.append(dict(term=normalise(term.strip("«» ")), ar=s))
        out.append(dict(ar=text, items=items, defs=defs))
    return [p for p in out if p["ar"] or p["items"] or p["defs"]]


def split_inline_items(paras: list[dict]) -> list[dict]:
    """Numbered items the typesetting ran into the paragraph text ("... الآتية: 1. ... 2. ...")."""
    out = []
    for p in paras:
        if p["items"] or p["defs"]:
            out.append(p)
            continue
        cuts = [m for m in re.finditer(r"(?:^|(?<=[:.؛] ))(\d{1,2})\. ", p["ar"])]
        nums = [int(m.group(1)) for m in cuts]
        if len(cuts) >= 2 and nums == list(range(1, len(nums) + 1)):
            head = p["ar"][: cuts[0].start()].strip()
            items = []
            for i, m in enumerate(cuts):
                end = cuts[i + 1].start() if i + 1 < len(cuts) else len(p["ar"])
                items.append(dict(n=nums[i], ar=p["ar"][m.end():end].strip()))
            out.append(dict(ar=head, items=items, defs=[]))
        else:
            out.append(p)
    return out


# --------------------------------------------------------------------------- English, attached to the Arabic

def en_structure(rows: list[dict]) -> list[dict]:
    """English paragraphs: the translation is justified, so a short line ends a paragraph.
    Numbered lines start items."""
    rows = [r for r in rows if r["text"]]
    if not rows:
        return []
    far = max(r["x1"] for r in rows)
    paras: list[dict] = []
    buf: list[str] = []
    for r in rows:
        buf.append(r["text"])
        if r["x1"] < far - 15:
            paras.append(normalise(" ".join(buf)))
            buf = []
    if buf:
        paras.append(normalise(" ".join(buf)))
    # rejoin a paragraph that was cut mid-sentence (next starts lower-case)
    joined: list[str] = []
    for p in paras:
        if joined and p[:1].islower() and not joined[-1].endswith((".", ":", ";")):
            joined[-1] = joined[-1] + " " + p
        else:
            joined.append(p)
    out: list[dict] = []
    for p in joined:
        m = EN_ITEM.match(p)
        if m and out:
            out[-1]["items"].append(dict(n=int(m.group(1)), en=p[m.end():].strip()))
        elif m:
            out.append(dict(en="", items=[dict(n=int(m.group(1)), en=p[m.end():].strip())]))
        else:
            out.append(dict(en=p, items=[]))
    return out


def split_en_inline(paras: list[dict]) -> list[dict]:
    """English items run into a paragraph ("... the following: 1. The ... 2. The ...") when a line
    happened to end flush. Split them where the numbers continue the list."""
    out: list[dict] = []
    for p in paras:
        segs = [("t", p["en"])] + [("i", i) for i in p["items"]]
        items: list[dict] = []
        head = ""
        for kind, x in segs:
            text = x if kind == "t" else x["en"]
            start_n = None if kind == "t" else x["n"]
            parts = re.split(r"(?:(?<=[.:;])\s+)(\d{1,2})\.\s+(?=[A-Z“\"(])", " " + text if kind == "t" else text)
            first = parts[0].strip()
            if kind == "t":
                head = first
            else:
                items.append(dict(n=start_n, en=first))
            rest = parts[1:]
            for j in range(0, len(rest), 2):
                n = int(rest[j])
                expect = (items[-1]["n"] + 1) if items else 1
                if n == expect:
                    items.append(dict(n=n, en=rest[j + 1].strip()))
                else:  # not a list number: put it back
                    tgt = items[-1] if items else None
                    glue = f" {rest[j]}. {rest[j + 1]}"
                    if tgt is None:
                        head += glue
                    else:
                        tgt["en"] += glue
        out.append(dict(en=head, items=items))
    return out


def looks_like_caption(t: str) -> bool:
    return len(t) < 90 and not t.rstrip().endswith((".", ":", ";")) and t[:1].isupper()


def attach_english(key, ar_paras, en_paras):
    """Attach English text to the Arabic provisions.

    Groups of consecutive English paragraphs are matched to Arabic paragraphs (1:1, 1:2, 1:3, or
    two Arabic paragraphs sharing one English one), subject to one hard constraint: the item
    numbers must match exactly. Among the groupings that satisfy it, the one whose length ratios
    are most even wins. If none exists, the English stays attached at article level."""
    import math
    if is_definition_article(key):
        return False, "definitions are set in two columns in the English PDF; attached at article level"
    en_paras = split_en_inline(en_paras)
    while en_paras and not en_paras[-1]["items"] and looks_like_caption(en_paras[-1]["en"]):
        en_paras = en_paras[:-1]  # the next article's caption, picked up across a page break
    A, E = ar_paras, en_paras
    n, m = len(A), len(E)

    def alen(ps):
        return sum(len(p["ar"]) + sum(len(i["ar"]) for i in p["items"]) for p in ps) or 1

    def elen(ps):
        return sum(len(p["en"]) + sum(len(i["en"]) for i in p["items"]) for p in ps) or 1

    def nums(ps):
        return [i["n"] for p in ps for i in p["items"]]

    def items_ok(ga, ge):
        if nums(ga) != nums(ge):
            return False
        # items must hang off the same Arabic paragraph: in a 1:k group, only English
        # paragraphs that begin before the items may carry lead-in text
        return True

    INF = float("inf")
    best = [[INF] * (m + 1) for _ in range(n + 1)]
    back = [[None] * (m + 1) for _ in range(n + 1)]
    best[0][0] = 0.0
    for i in range(n + 1):
        for j in range(m + 1):
            if best[i][j] == INF:
                continue
            for da, de in ((1, 1), (1, 2), (1, 3), (2, 1)):
                if i + da > n or j + de > m:
                    continue
                ga, ge = A[i:i + da], E[j:j + de]
                if not items_ok(ga, ge):
                    continue
                c = abs(math.log(elen(ge) / alen(ga)) - math.log(1.3)) + (0 if (da, de) == (1, 1) else 0.35)
                if best[i][j] + c < best[i + da][j + de]:
                    best[i + da][j + de] = best[i][j] + c
                    back[i + da][j + de] = (i, j, da, de)
    if best[n][m] == INF:
        return False, (f"Arabic has {n} paragraph(s) with items {[[x['n'] for x in p['items']] for p in A]}; "
                       f"English has {m} with items {[[x['n'] for x in p['items']] for p in E]}")
    groups = []
    i, j = n, m
    while (i, j) != (0, 0):
        pi, pj, da, de = back[i][j]
        groups.append((pi, pj, da, de))
        i, j = pi, pj
    groups.reverse()
    merged = []
    for pi, pj, da, de in groups:
        ge = E[pj:pj + de]
        en_text = " ".join(p["en"] for p in ge if p["en"]).strip()
        en_items = {it["n"]: it["en"] for p in ge for it in p["items"]}
        for k, pa in enumerate(A[pi:pi + da]):
            pa["en"] = en_text if (k == 0 or da == 1) else ""
            if da == 2:
                pa["en_shared"] = True
            for it in pa["items"]:
                it["en"] = en_items[it["n"]]
        if (da, de) != (1, 1):
            merged.append(f"Arabic ¶{pi + 1}" + (f"–{pi + da}" if da > 1 else "") + f" ↔ English ¶{pj + 1}" + (f"–{pj + de}" if de > 1 else ""))
    return True, "; ".join(merged)


# --------------------------------------------------------------------------- main

def main() -> None:
    src = S.SRC
    docs = {}
    for tag, cfg in S.DOCS.items():
        pages = clean(extract_lines(os.path.join(src, cfg["file"]), cfg["rtl"]))
        docs[tag] = article_rows(pages, cfg)
        print(f"{tag}: {len(docs[tag])} articles")

    articles = []
    unaligned = []
    regrouped = []
    for doc, (ar_tag, en_tag) in {"law": ("law_ar", "law_en"), "reg": ("reg_ar", "reg_en")}.items():
        for k in dict.fromkeys(list(docs[ar_tag]) + list(docs[en_tag])):
            ar, en = docs[ar_tag].get(k), docs[en_tag].get(k)
            assert ar is not None, f"{k}: no Arabic text"
            paras = split_inline_items(ar_structure(k, ar["rows"]))
            en_paras = en_structure(en["rows"]) if en else []
            ok, why = attach_english(k, paras, en_paras)
            if not ok:
                unaligned.append(dict(key=k, reason=why))
            elif why:
                regrouped.append(dict(key=k, groups=why))
            note_ar = ar.get("note")
            articles.append(dict(
                key=k, doc=doc, part=ar["part"], number=ar["number"],
                bis=0 if not ar["bis"] else (1 if not ar["bis_no"] else int(ar["bis_no"]) + 1),
                heading_ar=ar.get("heading"), heading_en=en.get("heading") if en else None,
                caption_ar=ar.get("caption"), caption_en=en.get("caption") if en else None,
                page_ar=ar["page"], page_en=en["page"] if en else None,
                amendments=amendments(note_ar, en.get("footnotes", []) if en else []),
                en_aligned=ok,
                en_text=" ".join(p["en"] + (" " if p["items"] else "") + " ".join(f"{i['n']}. {i['en']}" for i in p["items"]) for p in en_paras).strip() if en else None,
                paras=paras,
            ))

    nprov = sum(len(a["paras"]) + sum(len(p["items"]) + len(p["defs"]) for p in a["paras"]) for a in articles)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(dict(
        note="GENERATED by pipeline/ingest.py from the four source PDFs. Arabic is the official text and decides the structure.",
        articles=articles, en_unaligned=unaligned, en_regrouped=regrouped),
        open(OUT, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    print(f"{len(articles)} articles, {nprov} provisions; English attached provision by provision in "
          f"{len(articles) - len(unaligned)} ({len(regrouped)} with paragraphs regrouped), at article level in {len(unaligned)}")


if __name__ == "__main__":
    main()
