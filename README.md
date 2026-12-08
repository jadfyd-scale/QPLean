# QPLean: the Qatar procurement Law and Regulation in Lean 4, law first

Law No. 24 of 2015 on Regulating Tenders and Auctions and its Executive Regulation (Council of
Ministers Decision 16/2019, as amended), written in Lean 4 in three layers:

1. **Text.** The Arabic is authoritative and decides structure. Each article is a tree of
   provisions: paragraph (فقرة), item (بند), definition. The English is attached to a provision
   where the shapes match, otherwise to the article. References between provisions are extracted
   from both languages and resolved.
2. **Norms.** Each command in the text is a typed norm: kind (duty, prohibition, permission,
   power, definition, scope, exemption, penalty, gate, saving), actor, conditions, procedural
   steps, periods, amounts, and edges to other norms (exception, subject to, without prejudice,
   notwithstanding, unless, refers). Every field that comes from the text is a **span** into the
   Arabic, never a copied string. The generator prints each quote beside its span.
3. **Semantics.** Models that compute with the norms' figures: bonds, the bond timeline, fines,
   contract variations.

This project stands apart from the MoF rule pack (`../08_Rulepack/`). It reads the source PDFs
itself and imports nothing from the pack. An earlier, pack-shaped version (commit `9781c25`,
`08_Rulepack/lean/`) put one Lean object per pack rule, with the law as a citation. The rebuild
found two errors that the earlier version had proved, because it never saw the paragraphs involved
(see [Corrections](#corrections-the-law-first-encoding-forced)).

Lean 4 v4.36.0, core only (no Mathlib). Every result is a theorem with no `sorry` and no
`native_decide`: the kernel evaluates each check itself (`decide +kernel`).

## How the Lean is built from the PDFs

```mermaid
flowchart TD
    subgraph SRC["07_Archive: the four source PDFs"]
        LAR["Law 24/2015, Arabic"]
        LEN["Law 24/2015, English"]
        RAR["Regulation 16/2019, Arabic"]
        REN["Regulation 16/2019, English"]
    end

    ING["<b>pipeline/ingest.py</b><br/>PDF geometry → article → paragraph → item → definition<br/>Arabic decides the structure; English attached where shapes match<br/>amendment notes parsed"]
    TXT[("<b>law/text.json</b><br/>provision tree<br/>161 articles · 568 provisions")]

    ENC["<b>law/norms/*.json</b><br/>norms encoded by hand<br/>quotes copied from the Arabic"]
    REV["<b>law/reviews/*.json</b><br/>independent second reading"]
    CHK["<b>pipeline/check_norms.py</b><br/>fast pre-check: quotes found,<br/>markers and provisions covered"]

    GEN["<b>pipeline/gen_lean.py</b><br/>words → ids · references found and resolved<br/>quotes → spans · each check probed with #eval"]

    subgraph LEAN["lean/QPLean"]
        CORE["<b>Core/</b> (hand)<br/>types and check functions:<br/>Text · Refs · Norm · Graph"]
        GENL["<b>Gen/</b> (generated)<br/>Text · Words · Refs · Norms<br/>Checks: one exact theorem per check"]
        SEM["<b>Semantics/</b> (hand)<br/>Figures: every figure read from its norm<br/>BondGap · Bonds · Fines · Variations"]
    end

    KER{{"<b>lake build</b><br/>the kernel proves every check<br/>and every model theorem"}}

    LAR & RAR --> ING
    LEN & REN --> ING
    ING --> TXT
    TXT --> GEN
    TXT -.->|show.py| ENC
    ENC --> CHK
    CHK --> GEN
    ENC --> REV
    REV -.->|fix cycles| ENC
    GEN --> GENL
    CORE --> GENL
    GENL --> SEM
    LEAN --> KER
```

In words: `ingest.py` turns the four PDFs into one provision tree. People (here, Claude
encoders) read the Arabic and write norms as JSON, quoting the text. An independent reader
reviews them, and defects go through fix cycles. `gen_lean.py` resolves every quote to a span of
word positions and writes the Lean data. It asks Lean to evaluate each check, then writes the
result into a theorem. `lake build` has the kernel prove each of those theorems from the
definitions, so any change in the text or the norms that changes a result breaks the build.

## Quick start

```sh
uv run --with pymupdf python pipeline/ingest.py   # PDFs → law/text.json
python3 pipeline/check_norms.py                   # fast check of law/norms/*.json against the text
python3 pipeline/gen_lean.py                      # text and norms → lean/QPLean/Gen/*.lean
cd lean && lake build                             # about 2 minutes
lake env lean Axioms.lean                         # axioms behind the headline theorems: none is sorryAx
python3 pipeline/show.py reg-81                   # print an article's provisions, Arabic and English
```

## Layout

| Path | What | Written by |
|---|---|---|
| `pipeline/ingest.py`, `sources.py`, `pdf_extract.py` | PDFs → provision tree (`sources.py` holds file names and layout patterns) | hand |
| `pipeline/gen_lean.py`, `refs.py`, `norms.py`, `common.py` | provision tree and norms → Lean | hand |
| `pipeline/check_norms.py`, `show.py` | encoder tools | hand |
| `law/text.json` | the provision tree | `ingest.py` |
| `law/norms/*.json`, `law/norms/ENCODING.md` | the norm encodings, and the guide for encoders and reviewers | encoders |
| `law/reviews/*.json` | second readings | reviewers |
| `lean/QPLean/Core/Text.lean` | instruments, articles, provisions, definitions; structural checks | hand |
| `lean/QPLean/Core/Refs.lean` | references, targets, resolution, divergence between languages | hand |
| `lean/QPLean/Core/Norm.lean` | the norm type, spans, edges, coverage and marker checks, precedence | hand |
| `lean/QPLean/Core/Graph.lean` | acyclicity by rank certificate | hand |
| `lean/QPLean/Gen/*.lean` | text as word ids, references, one `def` per norm, and `Checks.lean` | `gen_lean.py` |
| `lean/QPLean/Semantics/Figures.lean` | every figure a model uses, read from its norm and pinned | hand |
| `lean/QPLean/Semantics/*.lean` | Calendar, BondGap, Bonds, Fines, Variations | hand |

## What the kernel checks

Each check is stated as an **exact** result, not "no faults". For example, `references = [21]`
lists the one reference that does not resolve, so a new fault or a fixed one breaks the build.
Results are positions, and the generated file glosses each position with its provision.

| Check | Result | Meaning |
|---|---|---|
| `ranges`, `slots`, `numbering` | `[]` | provisions tile each article; slots are well formed; no article is missing |
| `defn_place`, `dup_terms` | `[]` | definitions sit in the definitions article; no term is defined twice |
| `shared_terms` | 10 pairs | terms both instruments define; two of them, *Committee* and *Competent Department*, are defined in different words |
| `references` | `[21]` | Reg Art. 22's «الفقرتين السابقتين» ("the two preceding paragraphs"): as typeset, ¶2 has one preceding paragraph |
| `external_refs` | `[12, 66]` | CoM Decision 22/2016; MoEC Decision 250/2018 |
| `norm_spans`, `norm_edges` | `[]` | every quote lies in its article; every edge target exists |
| `coverage` | `[]` | every provision of an encoded article is quoted by some norm |
| `markers` | `[]` | every modal verb (يجب، يجوز، لا يجوز، يلتزم…) and override phrase (استثناءً من، مع مراعاة، بما لا يخل…) in an encoded article lies inside a norm of a fitting kind, or an edge of the matching kind |
| `markers_total`, `markers_left` | 263, 227 | markers in the whole text; markers in articles not yet encoded |
| `precedence_acyclic` | proved | the override edges between norms have no cycle |

## Pilot: what is encoded

Fourteen Regulation articles: the bonds chapter (Arts. 17–23, 26), award (29, 69), rejected items
and delay (78, 80), variations (81) and SMEs (108 bis). That is 63 hand-encoded norms, plus 33
generated from the definitions articles of both instruments.

**Second reading.** The method follows Canada's: an independent reader judges each norm on four
fields (kind, statement, conditions, edges). A norm agrees only if all four are right. Defects
go through a fix cycle, then a fresh reader re-reads the corrected norms.

| Round | Agree | Notes |
|---|---|---|
| First reading, Arts. 17–26 | 25 / 30 | kind and statement right everywhere; missing conditions and edge targets |
| First reading, Arts. 29–108 bis | 29 / 33 | three edges to whole articles that should name a norm; one manner read as a condition |
| **Overall first pass** | **54 / 63 (86%)** | |
| Re-read of the 9 corrected norms | 8 / 9 | the one defect was an over-correction (an extra edge to reg-21.1), fixed since |

No reader found a wrong kind, a wrong figure, a wrong unit or a missing norm.

## Semantics

No model writes a number. `Figures.lean` defines each figure by reading it from the norm that
states it, and a `fig_` theorem pins value, unit and bound together (for example,
`n_reg_19_2.periods.map Period.fig = [(120, .days, .atLeast)]`). If a norm file changes a figure,
or turns days into working days, the build fails at that norm. `actors` pins who holds each power
the models use.

### Corrections the law-first encoding forced

1. **The Head's waiver reaches the performance bond.** The earlier version proved
   `head_waiver_leaves_perf_bond`, which is false. Art. 21 ¶5 (reg-21.6) lets the Head, before
   tendering, exempt the performance bond in whole or in part. The categories match the tender
   bond's, plus warranty and maintenance services. The rule pack had no rule for that paragraph,
   so the earlier model never saw it. Now `head_waiver_reaches_perf_bond` holds, and so does
   `warranty_waiver_asymmetry`: for warranty and maintenance of QAR 500,000 or more, the Head may
   waive the performance bond but not the tender bond.
2. **Decreases above 20% belong to the Government Body.** The earlier model gave this power to
   the Head. Art. 81 ¶3 (reg-81.5) gives it to the Government Body, with the contractor's consent
   and no Minister (`no_minister_for_decreases`).
3. **Increases are never netted.** Art. 81 ¶5–6 (reg-81.9, reg-81.10) count increases apart from
   decreases. The model is now a history of change orders. Take a QAR 400M contract varied by +30M,
   −10M, then +25M: the net change is 45M, but the upward total is 55M, so the third order needs
   the Minister (`no_netting`). Once the upward total passes QAR 50M, every later increase needs
   the Minister (`minister_sticks`).

### Findings that stand

- **The tender-bond gap** (`BondGap`). The floor in reg-19.2 is 120 days. With a validity
  extension (reg-26.3), a foreign winner (reg-22.3) and the bond extension (reg-22.4), the
  performance bond can fall due on day 139. `least_cover` proves 139 is the least validity that
  covers every allowed award. `covered_without_extensions` proves 120 suffices when neither
  extension is used.
- **Bonds that depend on who bids** (`Bonds`). For an ordinary tender from QAR 500,000 up to the
  micro threshold, the Head can waive neither bond, yet a national micro company owes neither
  (reg-108bis.1). Tender documents need a bidder-specific clause (`bidder_specific_band`).
- **The QAR 50M threshold cannot bite below QAR 250M** within the 20% band
  (`no_minister_up_to_250M`).
- **Arabic and English part on Art. 81 ¶1.4**: the Arabic counts upward adjustments only
  (`en_reading_differs`).
- **Caps**: the delay fine never exceeds 10% of the contract, and the partial-delay fine never
  exceeds that cap. Storage never exceeds 30% of the items' value. Under ¶1.1, one hour late is a
  day late (`part_of_day_is_a_day`).

## Drafting candidates

These were raised by the encoders and readers while encoding the pilot. None has been reviewed
by a lawyer. Each is a question for one, not a finding.

- Reg 22: «الفقرتين السابقتين» refers to two preceding paragraphs where the typeset text has one,
  probably a leftover of the 2022 amendment (also caught by the kernel: `references = [21]`).
- Reg 17 ¶2: 10 calendar days where the article otherwise counts working days, and no start point.
- Reg 19 and 21: foreign cheques are accepted for the tender bond, but foreign guarantees for the
  performance bond.
- Reg 20 ¶2 drops "without request". Reg 21 ¶4 says the bond is retained "in full", against
  Reg 23's "what remains". Reg 21 ¶5 applies "before tendering" yet lists direct agreements.
- Reg 26: no floor on shortening validity, and no duty to extend the tender bond with the bid
  (the cause of the bond gap).
- Reg 80: no daily rate for delay fines; ¶1.1 says "day or part of a day" where ¶1.2 says "days";
  no cap on the additional period.
- Reg 81: Arabic بالزيادة against the English (¶1.4); "or" against "and" (¶1.3); "sum" against
  "number" (¶4); ¶3 lets a body cut more than 20% with no Minister; ¶2 is silent on whether ¶1.1–1.5
  apply; spare-parts pricing (¶4); unclear whether change orders below the threshold count (¶6).
- Reg 78 ¶2: the English mistranslates بمعرفتها. Reg 69: "secretary", not "secretariat".
  Reg 108 bis ¶4: المشار إليه refers to nothing earlier.
- Law 17/2024 amends several Law articles after the Regulation's last amendment (2022).

## Limits

- **Not reviewed by a lawyer.** Spans prove *where* a norm comes from, not that it is read
  rightly. The second reading measures agreement between readers, not correctness.
- **14 of 161 articles are encoded.** The text and references are complete. Norms, coverage and
  markers cover the pilot only. `markers_left = 227` is the work remaining.
- **Extraction is code.** Paragraph boundaries come from PDF geometry; references come from
  patterns. The kernel checks what was extracted, not what was missed. Paragraph references
  are extracted from the Arabic only, because the English runs paragraphs together.
- **Schema gaps the encoders reported**: no liability kind; no "unspecified" start for a period;
  no voting-rule field; periods stated without a number.
- No public holidays. Variations are modelled by value, not duration.

## Next steps

1. Have a procurement lawyer review the three corrections, the bond gap and the drafting
   candidates.
2. Encode the remaining articles in batches, each with a second reading. The pilot's 86% first-pass
   agreement, with no wrong kinds or figures, supports scaling up. `markers_left` measures progress.
3. Close the schema gaps above before the Law's penalty and grievance chapters.

## Credits

The method borrows from two public projects. This is independent work from the Qatari sources.

- [`richardsondx/lean-canadian-law`](https://github.com/richardsondx/lean-canadian-law): law as
  generated structural data, a provision tree before any interpretation, exact fault lists
  proved by `decide`, positions instead of searches, and a second reading with fix cycles.
- Lexifina, [*Formalizing the US tax code*](https://lexifina.com/blog/formalizing-the-us-tax-code)
  and [`lexifina/global-law`](https://github.com/lexifina/global-law/tree/main/lean-proofs):
  drafting faults as kernel-checked certificates, and arithmetic modelled with theorems.
