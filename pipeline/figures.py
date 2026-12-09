"""The figure gate: every figure a norm records must be read out of the Arabic words it quotes.

For each `amounts[]` entry with a `value` and each `periods[]` entry with an `n`, this module
reads the quoted words (the span the quote resolves to) and checks three things against them:

  value   the number in the words: Western or Arabic-Indic digits, with thousands separators and
          parentheses («(50,000,000)»), or written out («خمسين مليون»، «مائة وعشرين»، «خمسة عشر»),
          a dual noun («يومي عمل»، «سنتين»، «شركتين» = 2), a lone noun («بيوم عمل»، «السنة» = 1),
          or a fraction of a value («نصف»، «ضعف»، «خُمس قيمة» = 50, 200, 20 percent);
  bound   the comparator, mapped to BOUNDS in norms.py (table COMPARATORS below), with a
          negation before a verb turning it over («لا يجوز أن تقل عن» → atLeast). No comparator
          reads as `exactly` («ثلاث سنوات»، «كل ستة أشهر»، «بواقع (1%)»، «سوى عطاء وحيد»). A bare
          «بعد ستة أشهر من تاريخ…» is a point in time (exactly); «بعد انقضاء / مرور / مضي» and
          «… يوماً يتم بعدها» are after the period has run (moreThan). «دون» is not a comparator:
          in this text it never precedes a figure («دون تجديده»، «دون عذر»);
  unit    days against working days («يوم عمل»), weeks, months, years, hours; QAR («ريال»)
          against percent («%»، «في المائة»، «بالمائة») against a bare count.

Where the words give the figure both in digits and in words («(120) مائة وعشرين»), the two must
agree. A disagreement is a drafting finding in the law, reported as such, not an encoding error.
Digits right after «المادة»، «الفقرة»، «البند»، «رقم»، «لسنة» are references, not figures.

Context. The quote alone decides the figure: a number is never taken from outside the quote.
If the quote holds several figures, the one attached to a unit of the entry's kind counts, and
two such figures that differ are a fault. The comparator comes from the quote; only where the
quote has none does the gate look at the context: up to LEFT = 4 words before the span (such as
«لا تجاوز» before a quote that starts at the figure) and up to RIGHT = 3 words after it (such as
«على الأقل»). A negation is looked for in the three words before a comparator verb, inside the
quote or not («لا يجوز أن | تقل مدة سريانه عن»). A unit noun may follow the figure in the
context. The context never crosses into another provision.

Figures that the words state by reference («خلال المدة المنصوص عليها في الفقرة الأولى») are
pinned in BY_REFERENCE to their source, which the gate reads in its place. Spans the gate cannot
read at all are pinned in ALLOWLIST with the figure a person checked and the reason. The result
is exact, like the kernel's checks: the gate fails on any fault, on a pinned entry that differs
from its pin, and on a pin that now reads cleanly or names no figure, so the lists cannot drift.

    python3 pipeline/figures.py         # the full report: every figure, read and checked
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import LAW, flatten, load_text, tokens  # noqa: E402

LEFT, RIGHT = 4, 3

# Figures stated by reference to another figure («المدة المنصوص عليها في الفقرة الأولى»), by
# (norm id, field, index in that field) → (the source, why). The gate reads the source from its
# own words and requires the same figure and unit; the bound too, unless these words state their
# own comparator («تجاوز النسبة المشار إليها» → moreThan). The norm must have an edge to the source.
BY_REFERENCE = {
    ("reg-12.2", "periods", 0): (("reg-12.1", "periods", 0), "«مماثلة»: renewal for periods like the first"),
    ("reg-20.1", "periods", 1): (("reg-20.1", "periods", 0), "«أو من تاريخ …»: a second start for the same seven working days"),
    ("reg-27.8", "amounts", 0): (("reg-18.2", "amounts", 0), "«النسب المُحددة بالمادة (18)»: the 5% of Reg Art. 18"),
    ("reg-52.4", "periods", 0): (("reg-52.2", "periods", 0), "«خلال هذه المدة»: the Head's seven working days"),
    ("reg-70.3", "periods", 0): (("reg-70.2", "periods", 0), "«المدة المنصوص عليها في الفقرة الأولى»"),
    ("reg-70.8", "periods", 0): (("reg-70.2", "periods", 0), "«المدة المنصوص عليها في الفقرة الأولى»"),
    ("reg-81.8", "amounts", 0): (("reg-81.1", "amounts", 0), "«نسبة التعديل المُشار اليها بالفقرة الأولى»"),
    ("reg-83.4", "amounts", 0): (("reg-83.1", "amounts", 0), "«النسبة المشار إليها»: the 20% of ¶1"),
}

# Figures the gate cannot read, by the same key → (the figure as pinned, why). Each is a known
# blind spot, checked by a person; the entry must still equal the pinned (figure, unit, bound).
ALLOWLIST = {
    ("reg-41.4", "periods", 1): ((10, "workingDays", "atMost"),
                                 "«على أن لا تتجاوز عشرين يوم عمل …، وعشرة أيام عمل»: one comparator governs both "
                                 "figures and stands seven words before this one, beyond the context"),
    ("reg-83.1", "amounts", 1): ((100, "percent", "exactly"),
                                 "«بقيمة الدفعة»: a guarantee worth the advance itself; 100% is implied, not written"),
    ("reg-85.6", "amounts", 1): ((100, "percent", "exactly"),
                                 "«بذات القيمة»: a guarantee worth the amount returned; 100% is implied, not written"),
}


def fold(w: str) -> str:
    """Spelling variants that carry no meaning here: hamza seats on alef, alef maqsura, ta marbuta."""
    return w.translate(str.maketrans("أإآٱىة", "اااايه"))


ONES = {"واحد": 1, "واحده": 1, "وحيد": 1, "اثنان": 2, "اثنين": 2, "اثنتان": 2, "اثنتين": 2,
        "ثلاث": 3, "ثلاثه": 3, "اربع": 4, "اربعه": 4, "خمس": 5, "خمسه": 5, "ست": 6, "سته": 6,
        "سبع": 7, "سبعه": 7, "ثمان": 8, "ثماني": 8, "ثمانيه": 8, "تسع": 9, "تسعه": 9, "عشر": 10, "عشره": 10}
TENS = {"عشرون": 20, "عشرين": 20, "ثلاثون": 30, "ثلاثين": 30, "اربعون": 40, "اربعين": 40, "خمسون": 50,
        "خمسين": 50, "ستون": 60, "ستين": 60, "سبعون": 70, "سبعين": 70, "ثمانون": 80, "ثمانين": 80,
        "تسعون": 90, "تسعين": 90}
HUNDREDS = {"مائه": 100, "مئه": 100, "مائتان": 200, "مائتين": 200, "مائتي": 200, "مئتين": 200,
            **{fold(p) + "مائه": n * 100 for p, n in (("ثلاث", 3), ("أربع", 4), ("خمس", 5), ("ست", 6),
                                                    ("سبع", 7), ("ثمان", 8), ("تسع", 9))}}
SCALES = {"الف": 1000, "الفين": 2000, "الاف": 1000, "مليون": 10**6, "مليونين": 2 * 10**6, "ملايين": 10**6,
          "مليار": 10**9}
NUMBER_WORDS = {**ONES, **TENS, **HUNDREDS, **SCALES}
# fractions of a value, as percent; the ambiguous ones (خمس is also "five") only before «قيمة»
FRACTIONS = {"نصف": 50, "ضعف": 200}
FRACTIONS_BEFORE_VALUE = {"خمس": 20, "ربع": 25, "عشر": 10}

# period nouns: singular, plural, dual (dual counts 2)
TIME_NOUNS = {
    "days": ({"يوم", "يوما"}, {"ايام"}, {"يومي", "يومين", "يومان"}),
    "hours": ({"ساعه"}, {"ساعات"}, {"ساعتين", "ساعتي"}),
    "weeks": ({"اسبوع", "اسبوعا"}, {"اسابيع"}, {"اسبوعين", "اسبوعي"}),
    "months": ({"شهر", "شهرا"}, {"اشهر", "شهور"}, {"شهرين", "شهري"}),
    "years": ({"سنه", "عام", "عاما"}, {"سنوات", "سنين", "اعوام"}, {"سنتين", "سنتي", "عامين"}),
}
COUNT_DUALS = {"شركتين", "عطاءين", "صورتين", "مرتين", "عضوين", "نسختين"}
REF_WORDS = {"ماده", "مادتين", "مواد", "فقره", "فقرتين", "بند", "بنود", "رقم", "سنه", "قانون", "قرار"}
NEGATIONS = {"لا", "ألا", "بألا", "وألا", "فلا", "ولا", "لن", "عدم", "بعدم"}

# Comparators, from what occurs in the corpus. Each is (words, bound, strength): the strongest
# in the window wins, the nearest to the figure among equals. A verb marked "neg" is turned over
# by a negation up to three words before it (لا تجاوز → atMost; لا تقل عن → atLeast).
COMPARATORS = [
    (("علي", "الاكثر"), "atMost", 3), (("حد", "اقصي"), "atMost", 3), (("اقصاها",), "atMost", 3),
    (("اقصاه",), "atMost", 3), (("او", "اقل"), "atMost", 3),
    (("علي", "الاقل"), "atLeast", 3), (("او", "اكثر"), "atLeast", 3), (("حد", "ادني"), "atLeast", 3),
    (("تجاوز",), "moreThan/neg", 2), (("يجاوز",), "moreThan/neg", 2), (("تتجاوز",), "moreThan/neg", 2),
    (("يتجاوز",), "moreThan/neg", 2), (("جاوز",), "moreThan/neg", 2), (("جاوزت",), "moreThan/neg", 2),
    (("تجاوزت",), "moreThan/neg", 2), (("يزيد",), "moreThan/neg", 2), (("تزيد",), "moreThan/neg", 2),
    (("زاد",), "moreThan/neg", 2), (("زادت",), "moreThan/neg", 2), (("اكثر", "من"), "moreThan/neg", 2),
    (("تقل",), "lessThan/neg", 2), (("يقل",), "lessThan/neg", 2), (("قل",), "lessThan/neg", 2),
    (("قلت",), "lessThan/neg", 2), (("اقل", "من"), "lessThan/neg", 2),
    (("بعد", "انقضاء"), "moreThan", 1), (("بعد", "مرور"), "moreThan", 1), (("بعد", "مضي"), "moreThan", 1),
    (("بعدها",), "moreThan", 1), (("بعده",), "moreThan", 1),
    (("قبل", "مرور"), "lessThan", 1), (("قبل", "انقضاء"), "lessThan", 1), (("قبل", "مضي"), "lessThan", 1),
    (("خلال",), "within", 0), (("غضون",), "within", 0),
]
TURN = {"moreThan": "atMost", "lessThan": "atLeast"}
DIGITS = re.compile(r"^([0-9٠-٩][0-9٠-٩,٬]*)([%٪]?)$")


def stems(w: str):
    """The word, then the word without a conjunction, a preposition and the article, in that order."""
    w = fold(w)
    out = [w]
    for p in ("و", "ف"):
        if w.startswith(p) and len(w) > 2:
            w = w[1:]
            out.append(w)
            break
    if w.startswith("لل") and len(w) > 3:
        w = "ال" + w[2:]
        out.append(w)
    elif w[:1] in ("ب", "ل", "ك") and len(w) > 2:
        out.append(w[1:])
        if w[1:].startswith("ال"):
            out.append(w[3:])
    if w.startswith("ال") and len(w) > 3:
        w = w[2:]
        out.append(w)
    return out


def stem_in(w: str, table) -> str | None:
    for s in stems(w):
        if s in table:
            return s
    return None


def digit_value(w: str):
    w = w.lstrip("وب")
    m = DIGITS.match(w)
    if not m:
        return None
    s = m.group(1).replace(",", "").replace("٬", "").translate(str.maketrans("٠١٢٣٤٥٦٧٨٩", "0123456789"))
    return int(s), bool(m.group(2))


def time_unit(ws, i):
    """The period unit of the noun at i, and how many it counts alone (1 singular, 2 dual, 0 plural)."""
    for unit, (sing, plur, dual) in TIME_NOUNS.items():
        s = stem_in(ws[i], sing | plur | dual)
        if s:
            if unit == "days" and i + 1 < len(ws) and stem_in(ws[i + 1], {"عمل"}):
                unit = "workingDays"
            return unit, (1 if s in sing else 2 if s in dual else 0)
    return None


def word_number(ws, i):
    """Read a written number starting at i: (value, next index), or None."""
    total, cur, j = 0, 0, i
    while j < len(ws):
        s = stem_in(ws[j], NUMBER_WORDS)
        if not s or (j > i and not (fold(ws[j]).startswith("و") or s in SCALES or s in ("عشر", "عشره"))):
            break
        if s in SCALES:
            cur = (cur or 1) * SCALES[s]
            total, cur = total + cur, 0
        elif s in ("عشر", "عشره") and j > i and stem_in(ws[j - 1], ONES):
            cur += 10
        else:
            cur += NUMBER_WORDS[s]
        j += 1
    return (total + cur, j) if j > i else None


def percent_at(ws, i):
    """Words at i that make the figure before them a percentage: «في المائة», «بالمائة»; length or 0."""
    if i < len(ws) and fold(ws[i]) == "في" and i + 1 < len(ws) and fold(ws[i + 1]) in ("المائه", "المئه"):
        return 2
    if i < len(ws) and fold(ws[i]) in ("بالمائه", "بالمئه"):
        return 1
    return 0


def read_figures(ws):
    """Every figure in the words: dicts with value, pos (first word), end, unit ('qar', 'percent',
    a period unit or None), digits and words (the two readings, where both are given)."""
    figs, i = [], 0
    while i < len(ws):
        w = ws[i]
        start = i
        d = digit_value(w)
        val, pct, dig, wrd = None, False, None, None
        if d and not (i and stem_in(ws[i - 1], REF_WORDS)):
            dig, pct = d
            val, i = dig, i + 1
            wn = word_number(ws, i)
            if wn:
                wrd, i = wn
        elif d:
            i += 1
            continue
        elif stem_in(w, FRACTIONS) or (stem_in(w, FRACTIONS_BEFORE_VALUE) and i + 1 < len(ws)
                                       and stem_in(ws[i + 1], {"قيمه"})):
            s = stem_in(w, FRACTIONS) or stem_in(w, FRACTIONS_BEFORE_VALUE)
            figs.append(dict(value={**FRACTIONS, **FRACTIONS_BEFORE_VALUE}[s], pos=start, end=i + 1, unit="percent",
                             digits=None, words=None, how="fraction"))
            i += 1
            continue
        else:
            wn = word_number(ws, i)
            if wn:
                wrd, i = wn
                val = wrd
        if val is None:
            tu = time_unit(ws, i)
            if tu and tu[1]:
                figs.append(dict(value=tu[1], pos=i, end=i + 1, unit=tu[0], digits=None, words=None,
                                 how="dual noun" if tu[1] == 2 else "lone noun"))
            elif stem_in(w, COUNT_DUALS):
                figs.append(dict(value=2, pos=i, end=i + 1, unit=None, digits=None, words=None, how="dual noun"))
            i += 1
            continue
        k = percent_at(ws, i)
        if k:
            pct, i = True, i + k
        unit = "percent" if pct else None
        if not unit and i < len(ws):
            if stem_in(ws[i], {"ريال", "ريالا"}):
                unit, i = "qar", i + 1
            else:
                tu = time_unit(ws, i)
                if tu:
                    unit, i = tu[0], i + (2 if tu[0] == "workingDays" else 1)
        figs.append(dict(value=val, pos=start, end=i, unit=unit, digits=dig, words=wrd, how="figure"))
    # a lone noun counts one only where the words give no other figure («بيوم عمل», not «اليوم التالي»)
    if any(f["how"] != "lone noun" for f in figs):
        figs = [f for f in figs if f["how"] != "lone noun"]
    return figs


def bare(w: str):
    """A comparator word as written, without a conjunction or a preposition; the article stays,
    so «الحد الأقصى» (a noun: the maximum quantity) does not read as «بحد أقصى» (at most)."""
    w = fold(w)
    out = [w]
    if w[:1] in ("و", "ف") and len(w) > 2:
        w = w[1:]
        out.append(w)
    if w[:1] in ("ب", "ل") and len(w) > 2:
        out.append(w[1:])
    return out


def match_at(ws, i, words):
    return all(i + k < len(ws) and words[k] in bare(ws[i + k]) for k in range(len(words)))


def read_bound(ws, near, lo=0, hi=None):
    """The strongest comparator in ws[lo:hi], the nearest to position `near` among equals:
    (bound, strength, position), or None. A negation is looked for in the three words before a
    verb even outside [lo, hi), since encoders often quote from the verb («تقل مدة سريانه عن»)."""
    best = None
    for i in range(lo, len(ws) if hi is None else hi):
        for words, bound, strength in COMPARATORS:
            if not match_at(ws, i, words):
                continue
            if bound.endswith("/neg"):
                bound = bound[:-4]
                if any(ws[k] in NEGATIONS for k in range(max(0, i - 3), i)):
                    bound = TURN[bound]
            key = (strength, -abs(i - near))
            if best is None or key > best[0]:
                best = (key, bound, i)
            break
    return (best[1], best[0][0], best[2]) if best else None


def read_entry(field, e, words, s, n):
    """What the words say about one amount or period whose quote is words[s:s+n]: a dict with
    the figure read (or None), its unit, the bound, and problems against the entry `e`."""
    lo, hi = max(0, s - LEFT), min(len(words), s + n + RIGHT)
    win = words[lo:hi]
    q0, q1 = s - lo, s - lo + n
    figs = [f for f in read_figures(win) if q0 <= f["pos"] < q1]
    want = e["value"] if field == "amounts" else e["n"]
    unit = e.get("unit", "unstated")
    out = dict(fig=None, value=None, unit=None, bound=None, strength=-1, note="", problems=[], drafting=[])
    for f in figs:
        if f["digits"] is not None and f["words"] is not None and f["digits"] != f["words"]:
            out["drafting"].append(f"digits {f['digits']} but words {f['words']}")
    # the comparator: from the quote; from the context only where the quote has none
    near = figs[0]["pos"] if figs else q0
    b = read_bound(win, near, q0, q1) or read_bound(win, near)
    if b:
        out["bound"], out["strength"] = b[0], b[1]
        if not q0 <= b[2] < q1:
            out["note"] += f" [comparator from context: «{' '.join(win[b[2]:b[2] + 2])}»]"
    else:
        out["bound"] = "exactly"
    if not figs:
        return out
    if field == "periods":
        typed = [f for f in figs if f["unit"] in TIME_NOUNS or f["unit"] == "workingDays"]
    else:
        typed = [f for f in figs if f["unit"] == {"qar": "qar", "percent": "percent"}.get(unit)]
    pool = typed or figs
    values = sorted({f["value"] for f in pool})
    fig = next((f for f in pool if f["value"] == want), pool[0])
    if len(values) > 1:
        out["problems"].append(f"several figures {values} in the quote")
    got = fig["unit"]
    if field == "periods" and got is None:
        got = next((time_unit(win, k)[0] for k in range(fig["end"], len(win)) if time_unit(win, k)), None)
    if field == "amounts" and got is None:
        got = "qar" if any(stem_in(w, {"ريال", "ريالا"}) for w in win[fig["end"]:fig["end"] + RIGHT]) else "count"
    out.update(fig=fig, value=fig["value"], unit=got)
    if fig["digits"] is not None and fig["words"] is not None:
        out["note"] = f" (digits {fig['digits']}, words {fig['words']})" + out["note"]
    if fig["how"] != "figure":
        out["note"] = f" [{fig['how']}]" + out["note"]
    return out


def judge(e, field, r, source=None):
    """Problems of entry `e` against reading `r`. With a `source` (the entry and reading of the
    figure this one refers to), the figure and unit come from the source, and so does the bound
    unless the words state a comparator of their own (a verb, or an explicit cap or floor)."""
    want = e["value"] if field == "amounts" else e["n"]
    unit = e.get("unit", "unstated")
    probs = list(r["problems"])
    if source:
        se, sr = source
        value, got, bound = se.get("value", se.get("n")), se.get("unit", "unstated"), r["bound"]
        if r["strength"] < 2:
            bound = se["bound"]
        if judge(se, field, sr):
            probs.append("its source does not read cleanly")
    else:
        value, got, bound = r["value"], r["unit"], r["bound"]
        if value is None:
            return ["no figure in the quoted words"]
    if value != want:
        probs.append(f"value {want} but the words say {value}")
    if got != unit:
        probs.append(f"unit {unit} but the words say {got or 'none'}")
    if bound != e["bound"]:
        probs.append(f"bound {e['bound']} but the words say {bound}")
    return probs


def entries(doc):
    """Every amount and period with a figure: (norm, field, index, entry)."""
    for nm in doc["norms"]:
        for field, has in (("amounts", "value"), ("periods", "n")):
            for i, e in enumerate(nm.get(field, [])):
                if has in e:
                    yield nm, field, i, e


def reading_of(R, key, nm, field, e):
    j, s, n = R.span(key, e.get("at", nm["at"]), e["quote"], e.get("occurrence", 1))
    return read_entry(field, e, [w for w, _, _ in R.toks[j]], s, n)


def gate(R, docs, everything=None):
    """Read every figure in `docs` (parsed norm files); by-reference sources are looked up in
    `everything` (all norm files). Returns lists ok, byref, allowlisted, faults, stale, drafting,
    and counts."""
    out = dict(ok=[], byref=[], allowlisted=[], faults=[], stale=[], drafting=[], counts=dict(amounts=0, periods=0))
    idx = {(nm["id"], f, i): (d["article"], nm, e) for d in (everything or docs) for nm, f, i, e in entries(d)}
    loaded = {nm["id"] for d in docs for nm in d["norms"]}
    seen = set()
    for doc in docs:
        key = doc["article"]
        for nm, field, i, e in entries(doc):
            out["counts"][field] += 1
            ref = (nm["id"], field, i)
            r = reading_of(R, key, nm, field, e)
            row = dict(ref=ref, quote=e["quote"], entry=e, reading=r)
            for d in r["drafting"]:
                out["drafting"].append(dict(row, problems=[d]))
            plain = judge(e, field, r)
            if ref in BY_REFERENCE:
                seen.add(ref)
                src, why = BY_REFERENCE[ref]
                if not plain:
                    out["stale"].append(dict(row, problems=["reads cleanly from its own words"]))
                elif src not in idx:
                    out["faults"].append(dict(row, problems=[f"source {src} names no figure"]))
                elif src[0] != nm["id"] and src[0] not in {x["target"] for x in nm.get("edges", [])}:
                    out["faults"].append(dict(row, problems=[f"no edge of {nm['id']} names its source {src[0]}"]))
                else:
                    sk, snm, se = idx[src]
                    probs = judge(e, field, r, (se, reading_of(R, sk, snm, src[1], se)))
                    out["byref" if not probs else "faults"].append(dict(row, problems=probs, reason=why, source=src))
            elif ref in ALLOWLIST:
                seen.add(ref)
                pin, why = ALLOWLIST[ref]
                have = (e.get("value", e.get("n")), e.get("unit", "unstated"), e["bound"])
                if not plain:
                    out["stale"].append(dict(row, problems=["reads cleanly from its own words"]))
                elif have != pin:
                    out["faults"].append(dict(row, problems=[f"pinned as {pin}, encoded as {have}"]))
                else:
                    out["allowlisted"].append(dict(row, problems=plain, reason=why))
            else:
                out["ok" if not plain else "faults"].append(dict(row, problems=plain))
    for ref in [*BY_REFERENCE, *ALLOWLIST]:
        if ref[0] in loaded and ref not in seen:
            out["stale"].append(dict(ref=ref, quote="", entry={}, reading=None, problems=["names no figure"]))
    return out


def fmt(row) -> str:
    e, r = row["entry"], row["reading"]
    head = f"{row['ref'][0]} {row['ref'][1]}[{row['ref'][2]}]"
    if r is None:
        return head
    read = "no figure" if r["value"] is None else f"{r['value']} {r['unit']}"
    return (f"{head} {e.get('value', e.get('n'))} {e.get('unit', 'unstated')} {e['bound']}"
            f"  «{row['quote']}»  read: {read} {r['bound']}{r['note']}")


def run(R, docs, verbose=False, everything=None) -> int:
    """Gate the figures of `docs`; print faults (and every row when verbose). Returns the number
    of failures: faults plus stale pins."""
    res = gate(R, docs, everything)
    for row in res["faults"]:
        print(f"  figure fault: {fmt(row)}: " + "; ".join(row["problems"]))
    for row in res["stale"]:
        print(f"  stale pin, remove it: {fmt(row)}: " + "; ".join(row["problems"]))
    for row in res["drafting"]:
        print(f"  drafting finding (digits and words disagree): {fmt(row)}: " + "; ".join(row["problems"]))
    if verbose:
        for row in res["ok"]:
            print(f"  ok     {fmt(row)}")
        for row in res["byref"]:
            print(f"  by ref {fmt(row)}  <- {row['source'][0]} {row['source'][1]}[{row['source'][2]}]: {row['reason']}")
        for row in res["allowlisted"]:
            print(f"  pinned {fmt(row)}: {row['reason']}")
    c = res["counts"]
    print(f"figures: {c['amounts']} amounts and {c['periods']} periods with a figure: {len(res['ok'])} read from their words, "
          f"{len(res['byref'])} by reference, {len(res['allowlisted'])} pinned unread, {len(res['faults'])} faults"
          + (f", {len(res['stale'])} stale pins" if res["stale"] else "")
          + (f"; {len(res['drafting'])} digit/word disagreements in the text" if res["drafting"] else ""))
    return len(res["faults"]) + len(res["stale"])


def load_docs(files=None):
    files = files or sorted((LAW / "norms").glob("*.json"))
    return [json.loads(f.read_text(encoding="utf-8")) for f in files]


def main(argv):
    import norms as N
    arts, provs = flatten(load_text())
    R = N.Resolver(arts, provs, [tokens(p["ar"]) for p in provs])
    files = [LAW / "norms" / (a if a.endswith(".json") else a + ".json") for a in argv] or None
    sys.exit(1 if run(R, load_docs(files), verbose=True, everything=load_docs()) else 0)


if __name__ == "__main__":
    main(sys.argv[1:])


