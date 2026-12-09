#!/usr/bin/env python3
"""Lists every theorem with the rules and provisions it rests on, in docs/THEOREMS.md.

    lake build
    lake env lean --run docs/assets/DeclMap.lean > docs/assets/declmap.json
    python3 pipeline/theorems.py            # writes docs/THEOREMS.md
    python3 pipeline/theorems.py --check    # fails if a model theorem rests on no rule

A theorem **rests on the law** when some generated declaration (`QP.Gen.*`: a rule `n_…`, a
provision `p_…`, a link `e_…`, or the lists built from them) is among the declarations its
statement and proof use, directly or through other declarations. The dependencies come from
the compiled library (docs/assets/DeclMap.lean), not from reading the source.

The rest are not claims about the law. In `Core/` they are infrastructure (graph and text
lemmas). In `Semantics/` and `Eval/` they are helper lemmas: arithmetic, calendars, the size of a
sweep, the generic "unknown" framework. Helpers live in a `Lemmas` sub-namespace, so that a name
outside one is a claim about the law. `--check` enforces that: a theorem in `Semantics/` or
`Eval/`, outside `Lemmas`, whose dependencies contain no `QP.Gen.*` declaration fails the build,
unless it is in `KEPT` (helpers the docs cite by name, kept under that name).
"""
from __future__ import annotations

import json
import re
import sys
import textwrap
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DECLMAP = ROOT / "docs" / "assets" / "declmap.json"
OUT = ROOT / "docs" / "THEOREMS.md"

# Helpers that rest on no rule but keep their public name, because docs/*.md, README.md,
# examples/ or bench/ cite them (or, for `Completions`, cite the three as a set).
KEPT = {
    "QP.Semantics.Partial.Completions.sound": "named in docs/TECHNICAL.md and Axioms.lean",
    "QP.Semantics.Partial.Completions.agrees": "one of the three generic guarantees, docs/PLAN.md #4",
    "QP.Semantics.Partial.Completions.relevant": "one of the three generic guarantees, docs/PLAN.md #4",
    "QP.Semantics.addWorkdays_le_span": "named in docs/GUIDE.md",
    "QP.Semantics.part_of_day_is_a_day": "named in docs/TECHNICAL.md",
    "QP.Query.chain_cites_own": "named in docs/TECHNICAL.md and Axioms.lean",
    "QP.Query.period_cites_own": "named in docs/TECHNICAL.md and Axioms.lean",
    "QP.Query.amount_cites_own": "named in docs/TECHNICAL.md",
}

# Lists built from every rule, provision or link: a theorem that reads one reads them all.
WHOLE = {
    "QP.Gen.norms": "all {rules} rules",
    "QP.Gen.links": "all {links} links between rules",
    "QP.Gen.provisions": "all {provisions} provisions",
}
# Other generated data a theorem may read, in plain words.
DATA = {
    "QP.Gen.articles": "the list of articles",
    "QP.Gen.words": "the words of every provision",
    "QP.Gen.refs": "the cross-references",
    "QP.Gen.defs": "the defined terms",
    "QP.Gen.markerWords": "the modal verbs and override phrases",
    "QP.Gen.vocab": "the word list",
    "QP.Gen.dutyTwins": "the duties stated twice",
    "QP.Gen.precedenceRank": "the precedence rank certificate",
    "QP.Gen.encodedArts": "the articles that carry rules",
}

MODEL_DIRS = ("QPLean.Semantics.", "QPLean.Eval.")


def load(path: Path = DECLMAP) -> dict:
    with open(path, encoding="utf-8") as f:
        return {d["name"]: d for d in json.load(f)}


def module_file(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


class Library:
    """Dependency cones over a declmap.json."""

    def __init__(self, by: dict):
        self.by = by
        sys.setrecursionlimit(20000)
        self.cone = lru_cache(None)(self._cone)
        self.named = lru_cache(None)(self._named)
        self.counts = dict(
            rules=sum(n.startswith("QP.Gen.n_") for n in by),
            links=sum(n.startswith("QP.Gen.e_") for n in by),
            provisions=sum(n.startswith("QP.Gen.p_") for n in by))

    def _cone(self, n: str) -> frozenset:
        s = set()
        for v in self.by[n]["uses"]:
            s.add(v)
            s |= self.cone(v)
        return frozenset(s)

    def _named(self, n: str) -> frozenset:
        """The cone, without going inside the whole-pack lists: what `n` reads one by one."""
        s = set()
        for v in self.by[n]["uses"]:
            s.add(v)
            if v not in WHOLE:
                s |= self.named(v)
        return frozenset(s)

    def theorems(self) -> list[str]:
        return [n for n, d in self.by.items() if d["kind"] == "theorem"]

    def on_law(self, n: str) -> bool:
        return n.startswith("QP.Gen.") or any(v.startswith("QP.Gen.") for v in self.cone(n))

    def rules(self, n: str) -> set[str]:
        return {v for v in self.cone(n) if v.startswith("QP.Gen.n_")}

    def named_rules(self, n: str) -> set[str]:
        return {v for v in self.named(n) if v.startswith("QP.Gen.n_")}

    def kind(self, n: str) -> str:
        """infrastructure, law, helper (in `Lemmas`, or kept), or unrooted (fails --check)."""
        m = self.by[n]["module"]
        if m.startswith("QPLean.Core."):
            return "infrastructure"
        if self.on_law(n):
            return "law"
        if ".Lemmas." in n or n in KEPT or not m.startswith(MODEL_DIRS):
            return "helper"
        return "unrooted"


# ---------------------------------------------------------------- reading the Lean sources

def rule_ids() -> dict[str, tuple[int, str]]:
    """`QP.Gen.n_reg_81_2` → (position in `norms`, "reg-81.2"), from the generated `id` field."""
    src = (ROOT / "QPLean" / "Gen" / "Norms.lean").read_text(encoding="utf-8")
    return {f"QP.Gen.{m[1]}": (int(m[3]), m[2]) for m in re.finditer(
        r'^def (n_\w+) : Norm :=\s*\{ id := "([^"]+)", ix := (\d+)', src, re.M)}


def provision_labels() -> dict[str, tuple[int, str, str]]:
    """`QP.Gen.p_reg_81_1_4` → (position, "Reg Art. 81", "¶1.4"), from the generated docstring."""
    src = (ROOT / "QPLean" / "Gen" / "Text.lean").read_text(encoding="utf-8")
    out = {}
    for m in re.finditer(r"^/-- (.+?) · #(\d+) -/\s*def (p_\w+) : Provision", src, re.M):
        art, _, para = m[1].partition(" ¶")
        out[f"QP.Gen.{m[3]}"] = (int(m[2]), art, "¶" + para if para else "")
    return out


_docs: dict[str, list[str]] = {}


def docstring(name: str, module: str) -> str:
    """The docstring right above `theorem <name>` in the module's file, or ""."""
    path = module_file(module)
    if module not in _docs:
        _docs[module] = path.read_text(encoding="utf-8").splitlines() if path.exists() else []
    lines = _docs[module]
    last = name.rsplit(".", 1)[-1]
    decl = re.compile(rf"^\s*(?:private |protected )?theorem\s+(?:[\w.]*\.)?{re.escape(last)}(?![\w.'!?])")
    for i, line in enumerate(lines):
        if not decl.match(line):
            continue
        j = i - 1
        while j >= 0 and lines[j].strip().startswith("@["):
            j -= 1
        if j < 0 or not lines[j].rstrip().endswith("-/") or "/-!" in lines[j]:
            return section(lines, i)
        k = j
        while k >= 0 and "/--" not in lines[k]:
            k -= 1
        if k < 0:
            return section(lines, i)
        text = "\n".join(lines[k:j + 1])
        return text[text.index("/--") + 3:text.rindex("-/")].strip()
    return ""


def section(lines: list[str], i: int) -> str:
    """For a theorem with no docstring: the heading of the `/-! … -/` section it sits in."""
    for k in range(i - 1, -1, -1):
        if lines[k].lstrip().startswith("/-!"):
            text = lines[k].lstrip()[3:]
            if "-/" in text:
                text = text[:text.index("-/")]
            return text.strip().lstrip("#").strip()
    return ""


ARABIC = re.compile("[؀-ۿ]")
END = re.compile(r"(?<!\bArt)(?<!\bArts)(?<!\bReg)(?<!\bNo)(?<!e\.g)(?<!i\.e)(?<!\bvs)[.!?](?=\s|$)")


def first_sentence(doc: str) -> str:
    """One line for a reader: the bold lead if the docstring has one, else its first sentence.
    Arabic quotations longer than a few words are shortened to «…»."""
    para = " ".join(doc.split("\n\n")[0].split())
    para = re.sub(r"«[^»]*»", lambda m: m[0] if not ARABIC.search(m[0]) or len(m[0]) <= 24 else "«…»", para)
    m = re.match(r"\*\*(.+?)\*\*", para)
    if m:
        s = m[1].strip()
    else:
        e = END.search(para)
        s = para[:e.end()] if e else para
    s = s.replace("**", "").strip()
    if s and s[-1] not in ".!?:":
        s += "."
    return s if len(s) <= 240 else s[:237].rstrip() + "…"


# ---------------------------------------------------------------- what an entry says

def compact(paras: list[str]) -> str:
    """¶1, ¶1.1, ¶1.2, ¶1.3, ¶2 → ¶1, ¶1.1–1.3, ¶2: runs of consecutive items collapse."""
    out: list[list] = []  # [top, first item, last item] or [label]
    for p in paras:
        m = re.fullmatch(r"¶(\d+)\.(\d+)", p)
        if m and out and len(out[-1]) == 3 and out[-1][0] == m[1] and out[-1][2] + 1 == int(m[2]):
            out[-1][2] = int(m[2])
        elif m:
            out.append([m[1], int(m[2]), int(m[2])])
        else:
            out.append([p])
    return ", ".join(o[0] if len(o) == 1 else f"¶{o[0]}.{o[1]}" + (f"–{o[0]}.{o[2]}" if o[2] > o[1] else "")
                     for o in out)


def group_provisions(ps: list[tuple[int, str, str]]) -> str:
    arts: dict[str, list[str]] = {}
    for _, art, para in sorted(ps):
        arts.setdefault(art, [])
        if para and para not in arts[art]:
            arts[art].append(para)
    return "; ".join(f"{a} {compact(p)}".strip() for a, p in arts.items())


def entry(lib: Library, n: str, ids, labels) -> tuple[str, str]:
    """(rules, text) for a theorem that rests on the law."""
    cone, named = lib.cone(n), lib.named(n)
    whole = [k for k in WHOLE if k in cone]
    if "QP.Gen.norms" in whole:
        rules = WHOLE["QP.Gen.norms"].format(**lib.counts)
    else:
        own = sorted((ids[r] for r in lib.named_rules(n) if r in ids))
        parts = [r for _, r in own]
        if "QP.Gen.links" in whole:
            joined = len(lib.rules(n))
            parts.insert(0, f"all {lib.counts['links']} links (joining {joined} rules)")
        rules = ", ".join(parts)
    if "QP.Gen.provisions" in cone:
        text = "the whole text"
    elif "QP.Gen.norms" in cone:
        text = ""  # every provision a rule quotes: implied by "all rules"
    else:
        text = group_provisions([labels[p] for p in named if p in labels])
    data = [DATA[d] for d in DATA if d in cone]
    if data:
        text = "; ".join(x for x in [text, ", ".join(data)] if x)
    return rules, text


ORDER_HINT = ["QPLean.Core.", "QPLean.Gen.", "QPLean.Semantics.", "QPLean.Eval."]


def module_order() -> list[str]:
    src = (ROOT / "QPLean.lean").read_text(encoding="utf-8")
    return re.findall(r"^import (\S+)", src, re.M)


def module_title(module: str) -> str:
    path = module_file(module)
    if path.exists():
        m = re.search(r"^# \S+: (.+)$", path.read_text(encoding="utf-8"), re.M)
        if m:
            t = m[1].strip()
            return t[0].upper() + t[1:]
    return {"QPLean.Gen.Checks": "Kernel checks on the text and the rules"}.get(module, module)


def namespace_of(names: list[str]) -> str:
    parts = [n.split(".")[:-1] for n in names]
    common = parts[0]
    for p in parts[1:]:
        k = 0
        while k < min(len(common), len(p)) and common[k] == p[k]:
            k += 1
        common = common[:k]
    if common and common[-1] == "Lemmas":
        common = common[:-1]
    return ".".join(common)


def short(n: str, ns: str) -> str:
    return n[len(ns) + 1:] if ns and n.startswith(ns + ".") else n


def render(lib: Library) -> str:
    ids, labels = rule_ids(), provision_labels()
    ths = lib.theorems()
    kinds = {n: lib.kind(n) for n in ths}
    law = [n for n in ths if kinds[n] == "law"]
    on_rule = [n for n in law if lib.rules(n)]
    whole = [n for n in law if "QP.Gen.norms" in lib.cone(n)]
    helpers = [n for n in ths if kinds[n] in ("helper", "unrooted")]
    infra = [n for n in ths if kinds[n] == "infrastructure"]
    named_rules = set().union(*(lib.named_rules(n) for n in law)) if law else set()
    any_rules = set().union(*(lib.rules(n) for n in law)) if law else set()
    c = lib.counts

    order = module_order()
    rank = {m: i for i, m in enumerate(order)}

    def by_module(names):
        out: dict[str, list[str]] = {}
        for n in names:
            out.setdefault(lib.by[n]["module"], []).append(n)
        mods = sorted(out, key=lambda m: (rank.get(m, len(order)), m))
        return [(m, out[m]) for m in mods]

    def source_order(m, names):
        lines = _docs.get(m) or (module_file(m).read_text(encoding="utf-8").splitlines()
                                 if module_file(m).exists() else [])
        _docs[m] = lines

        def pos(n):
            last = n.rsplit(".", 1)[-1]
            pat = re.compile(rf"^\s*(?:private |protected )?theorem\s+(?:[\w.]*\.)?{re.escape(last)}(?![\w.'!?])")
            return next((i for i, l in enumerate(lines) if pat.match(l)), len(lines))
        return sorted(names, key=lambda n: (pos(n), n))

    L = []
    w = L.append

    def para(text: str) -> None:
        w(textwrap.fill(text, 96, break_on_hyphens=False, break_long_words=False))
    w("# Theorems and what they rest on")
    w("")
    w("Generated by `pipeline/theorems.py` from `docs/assets/declmap.json` (the compiled library's")
    w("dependencies). Do not edit by hand. Regenerate after `lake build`:")
    w("")
    w("```sh")
    w("lake env lean --run docs/assets/DeclMap.lean > docs/assets/declmap.json")
    w("python3 pipeline/theorems.py")
    w("```")
    w("")
    para(f"The library has **{len(ths)} theorems**. **{len(law)} rest on the law**: among what their "
         "statement and proof use, directly or through a model, is a rule, a provision or another "
         f"part of the generated text. {len(on_rule)} of them rest on at least one rule; "
         f"{len(law) - len(on_rule)} on the text alone (articles, cross-references, words). The rest "
         f"are not claims about the law: {len(helpers)} helper lemmas (arithmetic, the working week, "
         f"the size of a sweep, the generic \"unknown\" framework) and {len(infra)} infrastructure "
         "theorems in `Core/`.")
    w("")
    w("| Theorems | Count |")
    w("|---|---:|")
    w(f"| rest on at least one rule | {len(on_rule)} |")
    w(f"| rest on the text alone | {len(law) - len(on_rule)} |")
    w(f"| helper lemmas: no rule, no text | {len(helpers)} |")
    w(f"| infrastructure (`Core/`) | {len(infra)} |")
    w(f"| **all** | **{len(ths)}** |")
    w("")
    para(f"{len(whole)} theorems check the whole pack at once and so rest on all {c['rules']} rules. "
         f"Leaving those aside, **{len(named_rules)} of the {c['rules']} rules** are read one by one by "
         "some theorem: a figure a model uses, a rule a check or a case names. Counting the "
         f"whole-pack checks, {len(any_rules)} are.")
    w("")
    para("Each entry gives the theorem's name, one line from its docstring, the rules it rests on "
         "(by id: `reg-81.2` is Regulation Article 81, rule 2) and the articles and paragraphs those "
         "rules quote. A rule a theorem reads through a model counts: `no_netting` never names "
         "reg-81.2, but the model it is about reads the QAR 50M threshold from it.")
    w("")
    w("## Theorems that rest on the law")
    for m, names in by_module(law):
        ns = namespace_of(names)
        w("")
        w(f"### {module_title(m)}")
        w("")
        w(f"`{m.replace('.', '/')}.lean`" + (f", namespace `{ns}`" if ns else ""))
        w("")
        for n in source_order(m, names):
            desc = first_sentence(docstring(n, m))
            rules, text = entry(lib, n, ids, labels)
            w(f"- **`{short(n, ns)}`**" + (f": {desc}" if desc else "") + " \\")
            bits = []
            if rules:
                bits.append(f"*Rules:* {rules}")
            if text:
                bits.append(f"*Text:* {text}")
            w("  " + " · ".join(bits))
    w("")
    w("## Helper lemmas")
    w("")
    para("These rest on no rule and no provision. They are steps in proofs (arithmetic, the working "
         "week, list facts, the size of a sweep) and the generic \"unknown\" framework, which holds "
         "for any model. They sit in a `Lemmas` sub-namespace; `pipeline/theorems.py --check` fails "
         "the build if a theorem in `Semantics/` or `Eval/` outside `Lemmas` rests on no rule. The "
         "few kept under their old names are cited by name in the docs.")
    for m, names in by_module(helpers):
        ns = namespace_of(names)
        w("")
        w(f"- `{m.replace('.', '/')}.lean`" + (f" (`{ns}`)" if ns else "") + ": " + ", ".join(
            f"`{short(n, ns)}`" + (f" (kept: {KEPT[n]})" if n in KEPT else "")
            + (" (**not in `Lemmas`**)" if kinds[n] == "unrooted" else "")
            for n in source_order(m, names)))
    w("")
    w("## Infrastructure")
    w("")
    w("Generic lemmas in `Core/`, true of any graph or text; the law theorems above use them.")
    w("")
    for m, names in by_module(infra):
        ns = namespace_of(names)
        for n in source_order(m, names):
            desc = first_sentence(docstring(n, m))
            w(f"- **`{short(n, ns)}`** (`{m.replace('.', '/')}.lean`)" + (f": {desc}" if desc else ""))
    return "\n".join(L) + "\n"


def check(lib: Library) -> int:
    ths = lib.theorems()
    bad = sorted(n for n in ths if lib.kind(n) == "unrooted")
    for n in sorted(KEPT):
        if n not in lib.by:
            print(f"theorems.py: note: KEPT names {n}, which no longer exists", file=sys.stderr)
        elif lib.on_law(n):
            print(f"theorems.py: note: KEPT names {n}, which now rests on the law", file=sys.stderr)
    for n in sorted(n for n in ths if ".Lemmas." in n and lib.on_law(n)):
        print(f"theorems.py: note: {n} is in Lemmas but rests on the law", file=sys.stderr)
    if bad:
        print(f"theorems.py: {len(bad)} theorem(s) in Semantics/ or Eval/ rest on no rule and are "
              "not in a `Lemmas` namespace:")
        for n in bad:
            print(f"  {n}  ({lib.by[n]['module']})")
        print("Either make the theorem rest on the law (read the figure from its rule), or move it "
              "into a `Lemmas` sub-namespace if it is a helper.")
        return 1
    law = sum(lib.kind(n) == "law" for n in ths)
    print(f"theorems.py: ok: {law} law theorems; every theorem in Semantics/ and Eval/ outside "
          "`Lemmas` rests on the law")
    return 0


def main(argv: list[str]) -> int:
    lib = Library(load())
    if "--check" in argv:
        return check(lib)
    OUT.write_text(render(lib), encoding="utf-8")
    print(OUT)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
