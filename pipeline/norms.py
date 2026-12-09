"""The norm layer: read law/norms/*.json, resolve every quote to a word span of its provision,
and write QPLean/Gen/Norms.lean.

A norm file is written by an encoder (docs/ENCODING.md). Quotes in it are Arabic strings;
this module finds each one, word for word after normalisation, in the provision named by `at`
(or the norm's own `at`), and fails loudly if it is not there. What reaches Lean is the span,
never the string: the quote shown beside each span in Norms.lean is cut from the law's text.

Definitions in Article 1 of each instrument, and the interpretation clause that introduces them,
are generated here mechanically: they need no encoder.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from common import LAW, art_label, lstr, slot_label, tokens

KINDS = {"duty", "prohibition", "permission", "power", "definition", "scope", "exemption", "penalty", "gate", "saving", "liability"}
ACTORS = {"head", "committee", "committeeChair", "committeeSecretary", "minister", "ministry", "department", "govBody",
          "competentDept", "requestingDept", "councilOfMinisters", "primeMinister", "bidder", "contractor", "instrument"}
STEPS = {"proposal", "request", "recommendation", "coordination", "consultation", "approval", "decision", "consent", "notification"}
UNITS = {"workingDays", "days", "weeks", "months", "years", "hours", "unstated"}
BOUNDS = {"within", "atLeast", "atMost", "exactly", "lessThan", "moreThan", "unstated"}
VOTE_WHAT = {"quorum", "decision"}
VOTE_RULES = {"majority", "absoluteMajority", "twoThirds", "unanimity"}
VOTE_BASES = {"present", "members"}
AMOUNT_UNITS = {"qar", "percent", "count", "unstated"}
EDGES = {"exception", "subjectTo", "withoutPrejudice", "notwithstanding", "unless", "refers"}


class EncodingError(Exception):
    pass


def parse_at(label: str):
    """'¶2' → ('para', 2); '¶1.3' → ('item', 1, 3); '¶1 def 4' → ('defn', 1, 4)."""
    m = re.fullmatch(r"¶(\d+)(?:\.(\d+)|\s+def\s+(\d+))?", label.strip())
    if not m:
        raise EncodingError(f"bad provision label {label!r} (use ¶k, ¶k.n or ¶k def j)")
    k = int(m.group(1))
    if m.group(2):
        return ("item", k, int(m.group(2)))
    if m.group(3):
        return ("defn", k, int(m.group(3)))
    return ("para", k)


class Resolver:
    def __init__(self, arts, provs, toks):
        self.arts, self.provs, self.toks = arts, provs, toks
        self.art_pos = {a["key"]: i for i, a in enumerate(arts)}

    def prov(self, art_key: str, at: str) -> int:
        a = self.arts[self.art_pos[art_key]]
        slot = parse_at(at)
        for j in range(a["first"], a["first"] + a["count"]):
            if tuple(self.provs[j]["slot"]) == slot:
                return j
        raise EncodingError(f"{art_key} has no provision {at}")

    def span(self, art_key: str, at: str, quote: str, occurrence: int = 1):
        j = self.prov(art_key, at)
        want = [w for w, _, _ in tokens(quote)]
        have = [w for w, _, _ in self.toks[j]]
        if not want:
            raise EncodingError(f"{art_key} {at}: empty quote")
        hits = [i for i in range(len(have) - len(want) + 1) if have[i:i + len(want)] == want]
        if len(hits) < occurrence:
            raise EncodingError(f"{art_key} {at}: quote not found verbatim: «{quote}»")
        start = hits[occurrence - 1]
        return (j, start, len(want))

    def render(self, sp) -> str:
        j, s, n = sp
        t = self.toks[j]
        return self.provs[j]["ar"][t[s][1]:t[s + n - 1][2]]


def prov_ident(arts, p) -> str:
    """The declaration of a provision: its article key and slot, as `¶k` → `_k`, `¶k.n` → `_k_n`,
    `¶k def j` → `_k_defj`. `p_reg_81_1_4` is Reg Art. 81 ¶1.4; `p_lawiss_2_1` is ¶1 of the Law's
    second issuance article."""
    slot = p["slot"]
    tail = {"para": lambda: f"{slot[1]}", "item": lambda: f"{slot[1]}_{slot[2]}",
            "defn": lambda: f"{slot[1]}_def{slot[2]}"}[slot[0]]()
    return "p_" + re.sub(r"[^A-Za-z0-9]", "_", arts[p["art"]]["key"]) + "_" + tail


def prov_idents(arts, provs) -> list[str]:
    names = [prov_ident(arts, p) for p in provs]
    if len(set(names)) != len(names):
        raise SystemExit("two provisions would get the same declaration name")
    return names


PROV_NAMES: list[str] = []   # set by `write`, read by `lean_span`


def lean_span(sp) -> str:
    return f"⟨{PROV_NAMES[sp[0]]}, {sp[1]}, {sp[2]}⟩"


def lean_actor(a) -> str:
    if isinstance(a, dict) and "other" in a:
        return f".other {lstr(a['other'])}"
    if a not in ACTORS:
        raise EncodingError(f"unknown actor {a!r} (use one of {sorted(ACTORS)} or {{\"other\": \"...\"}})")
    return f".{a}"


def ident(nid: str, prefix: str = "n_") -> str:
    return prefix + re.sub(r"[^A-Za-z0-9]", "_", nid)


# A duty the Law states and the Regulation restates (docs/PLAN.md #12(b)). The check
# `duty_twins` lists the norms that prevail over one statement and not over the other.
DUTY_TWINS = [("law-13.1", "reg-18.1"),   # lodge the tender bond
              ("law-13.2", "reg-21.2")]   # lodge the performance bond


def auto_definitions(R: Resolver):
    """Article 1 of each instrument: the interpretation clause and one definition norm per term."""
    out = []
    for key in ("law-1", "reg-1"):
        a = R.arts[R.art_pos[key]]
        intro = R.prov(key, "¶1")
        it = R.toks[intro]
        unless = [i for i, (w, _, _) in enumerate(it) if w == "ما" and i + 1 < len(it) and it[i + 1][0] == "لم"]
        edges = []
        if unless:
            i = unless[0]
            edges.append(dict(kind="unless", target="words", span=(intro, i, len(it) - i)))
        out.append(dict(id=f"{key}.0", art=key, kind="definition", actor="instrument",
                        statement=f"The definitions of {art_label(a)} apply throughout the instrument, unless the context requires otherwise.",
                        span=(intro, 0, len(it)), conditions=[], steps=[], periods=[], amounts=[], edges=edges,
                        origin="generated"))
        for j in range(a["first"], a["first"] + a["count"]):
            p = R.provs[j]
            if p["slot"][0] != "defn":
                continue
            out.append(dict(id=f"{key}.def{p['slot'][2]}", art=key, kind="definition", actor="instrument",
                            statement=f"Defines the term «{p['term']}».", span=(j, 0, len(R.toks[j])),
                            conditions=[], steps=[], periods=[], amounts=[], edges=[], origin="generated"))
    return out


def load_files(R: Resolver):
    out = []
    files = sorted((LAW / "norms").glob("*.json"))
    for f in files:
        doc = json.loads(f.read_text(encoding="utf-8"))
        key = doc["article"]
        if key not in R.art_pos:
            raise EncodingError(f"{f.name}: no article {key}")
        for n in doc["norms"]:
            ctx = f"{f.name} {n.get('id')}"
            try:
                if n["kind"] not in KINDS:
                    raise EncodingError(f"unknown kind {n['kind']!r}")
                at = n["at"]
                if n.get("conditions_logic", "all") not in ("all", "any"):
                    raise EncodingError("conditions_logic must be 'all' or 'any'")
                rec = dict(id=n["id"], art=key, kind=n["kind"], actor=n["actor"], statement=n["statement"],
                           span=R.span(key, at, n["quote"], n.get("occurrence", 1)),
                           conditions=[R.span(key, c.get("at", at), c["quote"], c.get("occurrence", 1)) for c in n.get("conditions", [])],
                           logic=n.get("conditions_logic", "all"),
                           steps=[], periods=[], amounts=[], edges=[], votes=[], origin=doc.get("encoder", "encoded"),
                           note=n.get("note", ""))
                lean_actor(n["actor"])
                for s in n.get("steps", []):
                    if s["kind"] not in STEPS:
                        raise EncodingError(f"unknown step kind {s['kind']!r}")
                    lean_actor(s["by"])
                    rec["steps"].append(dict(kind=s["kind"], by=s["by"], reasoned=bool(s.get("reasoned", False)),
                                             span=R.span(key, s.get("at", at), s["quote"], s.get("occurrence", 1))))
                for p in n.get("periods", []):
                    unit, bound = p.get("unit", "unstated"), p["bound"]
                    if unit not in UNITS or bound not in BOUNDS or ((bound == "unstated") != ("n" not in p)):
                        raise EncodingError(f"bad period {p} (a period with no figure has bound 'unstated' and no 'n')")
                    rec["periods"].append(dict(n=int(p.get("n", 0)), unit=unit, bound=bound, frm=p.get("from", ""),
                                               span=R.span(key, p.get("at", at), p["quote"], p.get("occurrence", 1))))
                for m in n.get("amounts", []):
                    m = {"unit": "unstated", **m}
                    if m["unit"] not in AMOUNT_UNITS or m["bound"] not in BOUNDS or ((m["bound"] == "unstated") != ("value" not in m)):
                        raise EncodingError(f"bad amount {m} (an amount with no figure has bound 'unstated' and no 'value')")
                    rec["amounts"].append(dict(value=int(m.get("value", 0)), unit=m["unit"], bound=m["bound"], of=m.get("of", ""),
                                               span=R.span(key, m.get("at", at), m["quote"], m.get("occurrence", 1))))
                for v in n.get("votes", []):
                    if v["what"] not in VOTE_WHAT or v["rule"] not in VOTE_RULES or v["of"] not in VOTE_BASES:
                        raise EncodingError(f"bad vote {v}")
                    rec["votes"].append(dict(what=v["what"], rule=v["rule"], of=v["of"], chair=bool(v.get("chair_casts", False)),
                                             span=R.span(key, v.get("at", at), v["quote"], v.get("occurrence", 1))))
                for e in n.get("edges", []):
                    if e["kind"] not in EDGES:
                        raise EncodingError(f"unknown edge kind {e['kind']!r}")
                    rec["edges"].append(dict(kind=e["kind"], target=e["target"],
                                             span=R.span(key, e.get("at", at), e["quote"], e.get("occurrence", 1))))
            except (KeyError, EncodingError) as ex:
                raise SystemExit(f"{ctx}: {ex}")
            out.append(rec)
    return out


def write(arts, provs, toks, gen: Path):
    R = Resolver(arts, provs, toks)
    PROV_NAMES[:] = prov_idents(arts, provs)
    norms = auto_definitions(R) + load_files(R)
    ids = {n["id"]: i for i, n in enumerate(norms)}

    def target(t):
        if t == "words":
            return ".words"
        if t in R.art_pos:
            return f".article {R.art_pos[t]}"
        raise SystemExit(f"edge target {t!r} is neither a norm id, an article key, nor 'words'")

    # Edges to norms become links: one declaration each, named after its source, kind and target.
    links, link_names = [], set()
    for n in norms:
        for e in n["edges"]:
            if e["target"] in ids:
                base = f"e_{ident(n['id'], '')}_{e['kind']}_{ident(e['target'], '')}"
                name, k = base, 1
                while name in link_names:
                    k += 1
                    name = f"{base}_{k}"
                link_names.add(name)
                links.append(dict(name=name, src=n["id"], kind=e["kind"], dst=e["target"], span=e["span"]))

    out = ["-- GENERATED by pipeline/gen_lean.py from law/norms/*.json. Do not edit by hand.",
           "-- Each «quote» below is cut from the provision's Arabic text by the generator, at the span beside it.",
           "import QPLean.Core.Norm\nimport QPLean.Gen.Text\n", "set_option maxRecDepth 100000\n", "namespace QP.Gen\nopen QP\n"]
    names = []
    for i, n in enumerate(norms):
        a = arts[R.art_pos[n["art"]]]
        j = n["span"][0]
        q = lambda sp: f"/- «{R.render(sp)}» -/"
        steps = ", ".join(f"{{ kind := .{s['kind']}, by_ := {lean_actor(s['by'])}, reasoned := {'true' if s['reasoned'] else 'false'}, span := {lean_span(s['span'])} }} {q(s['span'])}" for s in n["steps"])
        periods = ", ".join(f"{{ n := {p['n']}, unit := .{p['unit']}, bound := .{p['bound']}, from_ := {lstr(p['frm'])}, span := {lean_span(p['span'])} }} {q(p['span'])}" for p in n["periods"])
        amounts = ", ".join(f"{{ value := {m['value']}, unit := .{m['unit']}, bound := .{m['bound']}, of_ := {lstr(m['of'])}, span := {lean_span(m['span'])} }} {q(m['span'])}" for m in n["amounts"])
        edges = ", ".join(f"{{ kind := .{e['kind']}, target := {target(e['target'])}, span := {lean_span(e['span'])} }} {q(e['span'])}" for e in n["edges"] if e["target"] not in ids)
        votes = ", ".join(f"{{ what := .{v['what']}, rule := .{v['rule']}, of_ := .{v['of']}, chairCasts := {'true' if v['chair'] else 'false'}, span := {lean_span(v['span'])} }} {q(v['span'])}" for v in n.get("votes", []))
        conds = ", ".join(f"{lean_span(c)} {q(c)}" for c in n["conditions"])
        name = ident(n["id"])
        names.append(name)
        out.append(
            f"/-- **{n['id']}** · {art_label(a)} {slot_label(provs[j]['slot'])} · {n['kind']} · {n['origin']}\n\n"
            f"    «{R.render(n['span'])}»\n\n    {n['statement']}" + (f"\n\n    Note: {n['note']}" if n.get("note") else "") + " -/\n"
            f"def {name} : Norm :=\n"
            f"  {{ id := {lstr(n['id'])}, ix := {i}, art := {R.art_pos[n['art']]}, kind := .{n['kind']}, actor := {lean_actor(n['actor'])},\n"
            f"    statement := {lstr(n['statement'])},\n"
            f"    span := {lean_span(n['span'])},\n"
            f"    conditions := [{conds}], logic := .{n.get('logic', 'all')},\n"
            f"    steps := [{steps}],\n"
            f"    periods := [{periods}],\n"
            f"    amounts := [{amounts}],\n"
            f"    edges := [{edges}]" + (f",\n    votes := [{votes}]" if votes else "") + " }\n")
    out.append(f"/-- The {len(norms)} norms. -/")
    out.append("def norms : List Norm := [" + ", ".join(names) + "]\n")
    out.append("/-! ## Links between norms\n\nEach edge from one norm to another, as its own declaration. -/\n")
    for l in links:
        out.append(f"/-- {l['src']} · {l['kind']} → {l['dst']} · «{R.render(l['span'])}» -/\n"
                   f"def {l['name']} : Link := ⟨{ident(l['src'])}, .{l['kind']}, {ident(l['dst'])}, {lean_span(l['span'])}⟩\n")
    out.append(f"/-- The {len(links)} links, by source norm, in the order its edges are written. -/")
    out.append("def links : List Link := [" + ", ".join(l["name"] for l in links) + "]\n")
    for a, b in DUTY_TWINS:
        if a not in ids or b not in ids:
            raise SystemExit(f"duty twin {a!r} / {b!r} is not a norm")
    out.append("/-- Duties stated twice, once in the Law and once in the Regulation (docs/PLAN.md #12(b)). -/")
    out.append("def dutyTwins : List (Norm × Norm) := [" + ", ".join(f"({ident(a)}, {ident(b)})" for a, b in DUTY_TWINS) + "]\n")
    # rank certificate for the precedence relation
    prec = []
    for i, n in enumerate(norms):
        for e in n["edges"]:
            t = e["target"]
            if t in ids:
                if e["kind"] in ("exception", "notwithstanding"):
                    prec.append((ids[t], i))
                elif e["kind"] in ("subjectTo", "unless"):
                    prec.append((i, ids[t]))
    rank = rank_certificate(len(norms), prec)
    out.append("/-- Rank certificate for `precedence links` (every edge must drop in rank). -/")
    out.append(f"def precedenceRank : List Nat := {rank}\n")
    out.append("end QP.Gen\n")
    (gen / "Norms.lean").write_text("\n".join(out), encoding="utf-8")

    encoded_files = sorted({n["art"] for n in norms if n["origin"] != "generated"})
    checks = [
        ("norm_count", "Norms: generated definitions plus encoded norms.", "norms.length"),
        ("norm_index", "Each norm's `ix` is its position in `norms`.", "indexFaults norms", "norms"),
        ("prov_index", "Each provision's `ix` is its position in `provisions` (and so in `words`).", "provIndexFaults provisions", "provs"),
        ("link_count", "Links: edges from one norm to another, each its own declaration.", "links.length"),
        ("norm_spans", "Every span lies inside a provision of the norm's own article, the spans of the links it states included. (Ids are unique because each norm is a Lean definition named after its id.)", "spanFaults provisions words norms links", "norms"),
        ("norm_edges", "Every edge names an existing norm or article.", "edgeFaults articles norms links", "norms"),
        ("encoded_articles", "The articles that carry norms (positions).", "encodedArts", "arts"),
        ("coverage", "Provisions of encoded articles that no norm quotes.", "coverageFaults articles words norms links", "provs"),
        ("markers", "Modal verbs and override phrases in encoded articles that no norm or edge of a matching kind accounts for: (provision, word, marker).", "markerFaults markerWords articles words norms links", "provs"),
        ("markers_total", "Modal verbs and override phrases in the whole text.", "markersIn markerWords articles words (List.range articles.length)"),
        ("markers_left", "Of those, the ones in articles not yet encoded.", "markersIn markerWords articles words ((List.range articles.length).filter fun i => !encodedArts.contains i)"),
        ("precedence_rank", "Precedence edges between norms that break the rank certificate.", "rankFaults (precedence links) precedenceRank", "norms"),
        ("duty_twins", "Duties stated twice (`dutyTwins`): the norms that prevail over one statement but not over its twin, as (statement, twin, norm). Every exception to the tender and performance bonds is written against one statement only (docs/PLAN.md #12(b)).", "twinGaps links dutyTwins"),
    ]
    extra = ("/-- **No norm is, through a chain of exceptions and overrides, an exception to itself.** -/\n"
             "theorem precedence_acyclic : ∀ a, ¬ Reach (precedence links) a a :=\n"
             "  acyclic_of_rankOk _ _ (rankOk_of_no_faults _ _ precedence_rank)\n\n")
    stats = {}
    for n in norms:
        stats[n["kind"]] = stats.get(n["kind"], 0) + 1
    lets = [("encodedArts", "List Nat", "encoded articles norms", "The articles that carry norms, by position.")]
    return dict(imports=["QPLean.Gen.Norms", "QPLean.Core.Graph"], checks=checks, extra=extra, lets=lets, norms=norms, ids=ids,
                resolver=R, encoded=encoded_files, stats=stats)


def rank_certificate(n, pairs):
    """Longest-path ranks: rank[a] > rank[b] for every edge (a, b) when the graph has no cycle.
    On a cycle the ranks stop improving after n rounds and the faults show up in Lean."""
    rank = [0] * n
    for _ in range(n + 1):
        changed = False
        for a, b in pairs:
            if rank[a] <= rank[b]:
                rank[a] = rank[b] + 1
                changed = True
                if rank[a] > n:
                    return rank
        if not changed:
            break
    return rank
