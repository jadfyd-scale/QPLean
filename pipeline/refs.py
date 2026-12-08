"""Find the cross-references written in the Law and the Regulation, in Arabic and English.

This is code, not proof: a form the patterns miss is not checked. Every pattern below was
written against the forms the corpus actually uses (a survey of every phrase containing
مادة، فقرة، بند، قانون رقم، قرار), and the Arabic and English results are compared article
by article in Lean (`refDivergence`), which is how misses show up.
"""
from __future__ import annotations

import re

ORD_AR = {"الأولى": 1, "أولى": 1, "الثانية": 2, "ثانية": 2, "الثالثة": 3, "ثالثة": 3, "الرابعة": 4,
          "الخامسة": 5, "السادسة": 6, "السابعة": 7, "الثامنة": 8, "التاسعة": 9, "العاشرة": 10}
ORD_EN = {"first": 1, "second": 2, "third": 3, "fourth": 4, "fifth": 5, "sixth": 6, "one": 1,
          "two": 2, "three": 3, "four": 4}
ORD_AR_RX = "|".join(sorted(ORD_AR, key=len, reverse=True))

AR_DOC = r"(?:\s*من\s+(هذا\s+القانون|القانون|هذه\s+اللائح[ةـ]+|اللائح[ةـ]+))?"
AR_NAMED = re.compile(
    r"(?<!\S)(?:[وف]?(?:ب|ل)?(?:ال|ل)?)(?:مادة|مادتين|مواد)\s*\(\s*(\d+)\s*(?:/\s*فقرة\s+(" + ORD_AR_RX + r")\s*)?\)"
    r"((?:\s*(?:،|,|و)\s*\(\s*\d+\s*\))*)" + AR_DOC)
AR_ART_BACK = [(re.compile(r"المواد\s+الثلاث\s+السابقة"), 3), (re.compile(r"المادتين\s+السابقتين"), 2),
               (re.compile(r"(?<!\S)[وب]?(?:ال|لل)مادة\s+السابقة"), 1)]
AR_PARA_THIS = re.compile(r"(?<!\S)[وب]?(?:ال|لل)فقرة\s+(" + ORD_AR_RX + r")\s+من\s+هذه\s+المادة")
AR_PARAS_THIS = re.compile(r"(?<!\S)[وب]?(?:ال|لل)فقرتين\s+(" + ORD_AR_RX + r")\s+و\s*(" + ORD_AR_RX + r")\s+من\s+هذه\s+المادة")
AR_PARA_BACK = [(re.compile(r"(?<!\S)[وب]?(?:ال|لل)فقرتين\s+السابقتين"), 2),
                (re.compile(r"(?<!\S)[وب]?(?:ال|لل)فقرات\s+السابقة"), 1),
                (re.compile(r"(?<!\S)[وب]?(?:ال|لل)فقرة\s+السابقة"), 1)]
AR_EXTERNAL = [
    re.compile(r"(?:مرسوم\s+ب?قانون|القانون|قانون)\s+رقم\s*\(\s*(\d+)\s*\)\s*لسنة\s*(\d{4})"),
    re.compile(r"قرار\s+مجلس\s+الوزراء\s+رقم\s*\(\s*(\d+)\s*\)\s*لسنة\s*(\d{4})"),
    re.compile(r"قرار\s+وزير\s+\S+(?:\s+و\S+)?\s+رقم\s*\(\s*(\d+)\s*\)\s*لسنة\s*(\d{4})"),
    re.compile(r"القانون\s+المدني|قانون\s+العمل|قانون\s+التجارة|قانون\s+الشركات\s+التجارية"),
]

EN_DOC = r"(?:\s+of\s+(this|the)\s+(Law|Regulation))?"
EN_NAMED = re.compile(r"Articles?\s*\(\s*(\d+)\s*(?:/\s*(?:(?:Paragraph|Para\.?)\s+(\w+)|(\w+)\s+paragraph)\s*)?\)"
                      r"((?:\s*(?:,|and)\s*\(\s*\d+\s*\))*)" + EN_DOC, re.I)
EN_ART_BACK = [(re.compile(r"preceding three Articles", re.I), 3), (re.compile(r"preceding two Articles", re.I), 2),
               (re.compile(r"(?:previous|preceding|aforementioned) Article\b", re.I), 1)]
EN_PARA_THIS = re.compile(r"(first|second|third|fourth|fifth) paragraph of this Article", re.I)
EN_PARA_BACK = [(re.compile(r"(?:preceding|previous) two paragraphs|two preceding paragraphs", re.I), 2),
                (re.compile(r"(?:preceding|previous|above) paragraph\b", re.I), 1)]


def _doc_ar(word: str | None, site_doc: str) -> str:
    if not word:
        return site_doc
    return "law" if "القانون" in word else "reg"


def _doc_en(this_the: str | None, inst: str | None, site_doc: str) -> str:
    if not inst:
        return site_doc
    return "law" if inst.lower() == "law" else "reg"


def find(text: str, lang: str, site_doc: str):
    """Yield (words, target) pairs. Targets: ('art', doc, num, bis), ('para_this', k),
    ('para_art', doc, num, k), ('art_back', back), ('para_back', back), ('external', what)."""
    if not text:
        return
    if lang == "ar":
        for m in AR_NAMED.finditer(text):
            doc = _doc_ar(m.group(4), site_doc)
            nums = [int(m.group(1))] + [int(x) for x in re.findall(r"\d+", m.group(3) or "")]
            if m.group(2):
                yield m.group(0), ("para_art", doc, nums[0], ORD_AR[m.group(2)])
                nums = nums[1:]
            for n in nums:
                yield m.group(0), ("art", doc, n, 0)
        for rx, k in AR_ART_BACK:
            for m in rx.finditer(text):
                for b in range(1, k + 1):
                    yield m.group(0), ("art_back", b)
        for m in AR_PARA_THIS.finditer(text):
            yield m.group(0), ("para_this", ORD_AR[m.group(1)])
        for m in AR_PARAS_THIS.finditer(text):
            yield m.group(0), ("para_this", ORD_AR[m.group(1)])
            yield m.group(0), ("para_this", ORD_AR[m.group(2)])
        for rx, k in AR_PARA_BACK:
            for m in rx.finditer(text):
                for b in range(1, k + 1):
                    yield m.group(0), ("para_back", b)
        for rx in AR_EXTERNAL:
            for m in rx.finditer(text):
                w = m.group(0)
                if re.search(r"\(\s*24\s*\)\s*لسنة\s*2015", w):
                    continue  # the Law itself
                yield w, ("external", w)
    else:
        for m in EN_NAMED.finditer(text):
            doc = _doc_en(m.group(5), m.group(6), site_doc)
            nums = [int(m.group(1))] + [int(x) for x in re.findall(r"\d+", m.group(4) or "")]
            pw = m.group(2) or m.group(3)
            if pw:
                k = ORD_EN.get(pw.lower())
                if k:
                    yield m.group(0), ("para_art", doc, nums[0], k)
                    nums = nums[1:]
            for n in nums:
                yield m.group(0), ("art", doc, n, 0)
        for rx, k in EN_ART_BACK:
            for m in rx.finditer(text):
                for b in range(1, k + 1):
                    yield m.group(0), ("art_back", b)
        # Paragraph references are not taken from the English: the translation's paragraphing
        # is recovered from layout and is not reliable (Reg Art. 17 runs two paragraphs together),
        # and the Arabic, which is checked, is the law.
