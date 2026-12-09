# QPLean: technical reference

The overview is in [README.md](../README.md). This file is the detail: how the pipeline works, what
the kernel checks, the second-reading results, the semantics, and the limits.

## Overview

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

This project stands apart from the MoF rule pack (`08_Rulepack/` in the MoF repo). It reads the source PDFs
itself and imports nothing from the pack. An earlier, pack-shaped version (commit `9781c25`,
`08_Rulepack/lean/`) put one Lean object per pack rule, with the law as a citation. The rebuild
found two errors that the earlier version had proved, because it never saw the paragraphs involved
(see [Corrections](#corrections-the-law-first-encoding-forced)).

Lean 4 v4.36.0, core only (no Mathlib). Every result is a theorem with no `sorry` and no
`native_decide`: the kernel evaluates each check itself (`decide +kernel`).

## How the Lean is built from the PDFs

```mermaid
flowchart TD
    subgraph SRC["sources/: the four source PDFs"]
        LAR["Law 24/2015, Arabic"]
        LEN["Law 24/2015, English"]
        RAR["Regulation 16/2019, Arabic"]
        REN["Regulation 16/2019, English"]
    end

    ING["<b>pipeline/ingest.py</b><br/>PDF geometry → article → paragraph → item → definition<br/>Arabic decides the structure; English attached where shapes match<br/>amendment notes parsed"]
    TXT[("<b>law/text.json</b><br/>provision tree<br/>161 articles · 567 provisions")]

    ENC["<b>law/norms/*.json</b><br/>norms encoded by hand<br/>quotes copied from the Arabic"]
    REV["<b>law/reviews/*.json</b><br/>independent second reading"]
    CHK["<b>pipeline/check_norms.py</b><br/>fast pre-check: quotes found,<br/>markers and provisions covered"]

    GEN["<b>pipeline/gen_lean.py</b><br/>words → ids · references found and resolved<br/>quotes → spans · each check probed with #eval"]

    subgraph LEAN["QPLean/"]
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
word positions and writes the Lean data. Each provision, norm and link between norms is its own
declaration: a span names the provision it quotes (`⟨p_reg_81_1, 40, 9⟩`), and a link names both
norms (`e_law_7_4_exception_law_13_1`). So Lean's dependency graph runs from each rule to the
provisions it quotes and from each link to its two rules, and renumbering a list cannot silently
retarget anything. It asks Lean to evaluate each check, then writes the
result into a theorem. `lake build` has the kernel prove each of those theorems from the
definitions, so any change in the text or the norms that changes a result breaks the build.

## Quick start

```sh
uv run --with pymupdf python pipeline/ingest.py   # PDFs → law/text.json
python3 pipeline/check_norms.py                   # fast check of law/norms/*.json against the text
python3 pipeline/gen_lean.py                      # text and norms → QPLean/Gen/*.lean
lake build                                        # about 3 minutes
lake env lean Axioms.lean                         # axioms behind the headline theorems: none is sorryAx
lake env lean examples/TwoCases.lean              # two worked cases (not part of the library build)
lake env lean examples/Exemptions.lean            # bond exemptions collected from the norm graph
lake env lean examples/Unknown.lean               # answers that say "unknown" when a fact is missing
python3 pipeline/figures.py                       # the figure gate, row by row
python3 pipeline/show.py reg-81                   # print an article's provisions, Arabic and English
```

## Layout

| Path | What | Written by |
|---|---|---|
| `pipeline/ingest.py`, `sources.py`, `pdf_extract.py` | PDFs → provision tree (`sources.py` holds file names and layout patterns) | hand |
| `pipeline/gen_lean.py`, `refs.py`, `common.py` | provision tree → Lean (one `def` per provision), references | hand |
| `pipeline/norms.py` | resolves quotes to spans; writes `Norms.lean` (norms, links, rank certificate) and the norm checks | hand |
| `pipeline/check_norms.py`, `show.py` | encoder tools | hand |
| `pipeline/figures.py` | the figure gate: each amount and period against the number, comparator and unit its Arabic states | hand |
| `law/text.json` | the provision tree | `ingest.py` |
| `law/norms/*.json`, `docs/ENCODING.md` | the norm encodings, and the guide for encoders and reviewers | encoders |
| `law/reviews/*.json` | second readings, and re-reads after fix cycles (`recheck-*.json`) | reviewers |
| `docs/DRAFTING.md` | drafting candidates raised while encoding, for a lawyer | encoders, reviewers |
| `QPLean/Core/Text.lean` | instruments, articles, provisions (one declaration each, with `ix`), definitions; structural checks | hand |
| `QPLean/Core/Refs.lean` | references, targets, resolution, divergence between languages | hand |
| `QPLean/Core/Norm.lean` | the norm type, spans (naming their provision), edges and links, coverage and marker checks, precedence, duty twins | hand |
| `QPLean/Core/Graph.lean` | acyclicity by rank certificate | hand |
| `QPLean/Gen/*.lean` | one `def` per provision (`p_…`), per norm (`n_…`) and per link between norms (`e_…`), text as word ids, references, and `Checks.lean` | `gen_lean.py` |
| `QPLean/Semantics/Figures.lean` | every figure a model uses, read from its norm and pinned | hand |
| `QPLean/Semantics/*.lean` | Calendar, BondGap, Bonds, Fines, Variations | hand |
| `QPLean/Semantics/Boundaries.lean` | every threshold run just below, at and just above, as literals, with the Arabic quoted | hand |
| `QPLean/Semantics/Sweeps.lean` | exhaustive checks over finite fact domains, each with a pinned result | hand |
| `QPLean/Semantics/Answer.lean` | the generic "unknown" front end: `Answer`, `Completions`, and soundness, agreement and relevance proved once for any model | hand |
| `QPLean/Semantics/Partial.lean` | the bonds and variations models over `Answer.lean`: `known` or `unknown`, naming the facts that matter | hand |
| `QPLean/Semantics/Query.lean` | the query layer: who approves, how long, how much, read from any norm's typed fields with its citation; whole-pack checks on the norms' content | hand |
| `bench/` | the pre-registered benchmark: Lean models against direct reading (`RESULTS.md`) | see `bench/PREREGISTRATION.md` |
| `QPLean/Eval/Cases.lean` | the answer key for the auditor's `lean_oracle` eval set | hand |
| `examples/*.lean` | worked cases to run with `lake env lean`; outside the library build | hand |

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
| `norm_spans`, `norm_edges` | `[]` | every quote, the links' included, lies in its article; every edge's article exists and both ends of every link are norms |
| `norm_index`, `prov_index` | `[]` | each norm's and each provision's `ix` is its position, so links and spans that name a declaration agree with the positional lists |
| `link_count` | 675 | edges from one norm to another, each its own declaration naming both |
| `duty_twins` | 11 triples | every exception to the tender bond (law-13.1 / reg-18.1) and the performance bond (law-13.2 / reg-21.2) is written against one statement of the duty only |
| `encoded_articles` | all 161 | every article carries at least one norm |
| `coverage` | `[]` | every provision of every article is quoted by some norm |
| `markers` | `[]` | every modal verb (يجب، يجوز، لا يجوز، يجب ألا، يلتزم…) and override phrase (استثناءً من، مع مراعاة، بما لا يخل…) lies inside a norm of a fitting kind, or an edge of the matching kind |
| `markers_total`, `markers_left` | 263, 0 | markers in the whole text; markers in articles not yet encoded |
| `precedence_acyclic` | proved | the override links between norms have no cycle |
| `figures` (pipeline, not kernel) | 97 read · 8 by reference · 3 pinned · 0 faults | every amount and period with a figure agrees with the number, comparator and unit its quoted Arabic states (digits or words; «لا تقل عن» → atLeast; «يوم عمل» → working days; «في المائة» → percent), and digits agree with words. `check_norms.py` and `gen_lean.py` fail otherwise |

## What is encoded

All 161 articles: the Law's 5 issuance articles and 43 articles, and the Regulation's 3 issuance
articles and 110 articles. That is 756 hand-encoded norms (158 from the Law, 598 from the
Regulation) in 159 files, plus 33 generated from the definitions articles of both instruments:
789 in all. By kind: duty 394, power 174, definition 92, prohibition 37, penalty 26, scope 20,
permission 13, gate 11, liability 10, exemption 7, saving 5.

The pilot came first: fourteen Regulation articles, the bonds chapter (Arts. 17–23, 26), award
(29, 69), rejected items and delay (78, 80), variations (81) and SMEs (108 bis), 63 norms. The
other 145 articles followed in 16 batches by chapter, each with its own encoder and an
independent reader.

Before scaling up, the schema closed the gaps the pilot's encoders had reported: a `liability`
kind; periods and amounts stated without a figure (`"bound": "unstated"`); a missing start for a
period; and `votes` for quorum and decision rules (Reg 13: a majority of members for a valid
meeting, a majority of those present to decide with the chair's side prevailing on a tie,
unanimity by circulation). The marker check also learned «يجب ألا» (must not) as a prohibition.

**Second reading.** The method follows Canada's: an independent reader judges each norm on four
fields (kind, statement, conditions, edges). A norm agrees only if all four are right. Defects
go through a fix cycle, then a fresh reader re-reads the corrected norms.

| Round | Agree | Notes |
|---|---|---|
| Pilot, first reading | 54 / 63 (86%) | missing conditions; edges to whole articles that should name a norm; one manner read as a condition |
| Pilot, re-read of the 9 corrected norms | 8 / 9 | the one defect was an over-correction (an extra edge to reg-21.1), fixed since |
| Remaining 145 articles, first reading: the Law | 140 / 156 (90%) | |
| Remaining 145 articles, first reading: the Regulation | 481 / 527 (91%) | |
| **Remaining 145 articles, first reading** | **621 / 683 (91%)** | wrong fields: edges 37, statement 12, conditions 12, kind 4; 2 commands missing |
| Re-read of the 78 corrected or added norms | 78 / 78 | a fresh reader for each half (`recheck-2a`, `recheck-2b`) |

In the full run, as in the pilot, most defects were edges: a target given as a whole article where
the text means one norm, or an edge list that covers only part of what the text refers to. The
second most common were list items recorded as conditions when they are contents ("the
announcement must state…"). The four wrong kinds were a forfeiture encoded as a power (a
penalty), two «الضوابط التي تحددها الإدارة» encoded as powers (duties: the Department must set
the controls; only their content is left to it, now the convention everywhere), and a «يجب ألا»
encoded as a duty because the marker check could not yet read it. The two missing commands
were a duty to hand over the site (Reg 70 ¶2) and who may be invited to a limited tender
(Law 5 ¶1). No reader found a wrong figure or a wrong unit.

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

### Boundary tests and sweeps

`fig_` theorems pin each figure, but not the comparator a model applies to it. `Boundaries.lean`
runs each model just below, at and just above every threshold: 5% and 10% bonds, QAR 500,000 and
1M, 90 days, 10, 5, 15 and 20 working days, the 120-day floor, 10% fine caps, one hour as one day,
30 days of storage, the 20% band both ways, QAR 50M, and the derived 139 days and 250M. The numbers
are literals and the expected answers come from the Arabic. All agree with the models. In whole
riyals the Minister first bites inside the band at QAR 250,000,005.

`Sweeps.lean` runs the models over every pattern of Bool facts × amounts at and around each
boundary, and pins the exact result: each comparator against its norm's bound `[]`; bonds monotone
in value and constant between boundaries `[]`; variations against the rules read from reg-81.1,
81.2, 81.4 and 81.5 over 10,944 patterns: no overlap, the same approvers, and no route in exactly
2,758 (increases above 20% outside urgent, funded construction); the Minister sticks over 10,512;
a history counts only through its two totals over 21,024; the latest performance-bond due day for
each choice of extensions, 111 to 139.

What the sweeps found (none is an arithmetic fault; see `PLAN.md` #12):

- ¶1 of Reg 81 gives the Head a route without funds (2,320 patterns), though ¶1.2 makes funds a
  control for every ¶1 variation; the model checks funds only for the ¶2 route.
- A larger decrease moves the decision from the Head to the Government Body, as ¶3 says.
- Each bond exception is linked to only one of the duty's two statements (law-13.1 or reg-18.1,
  law-13.2 or reg-21.2); the bonds model takes the union by hand. The Regulation's
  performance-bond exemptions point at reg-21.2, the form of the bond.
- reg-27.8 (technical-envelope-only tenders) and reg-54.5 (framework contracts) change the bond
  base, and the bond checks ignore them.

### Unknown answers

The models take every fact as given, so a fact nobody stated reads as `false` or `0`.
`Partial.lean` lets each fact of the bonds and variations models be missing. An answer is
`known a`, or `unknown ms`, where `ms` names the missing facts the answer turns on. The QAR 750,000
supply tender asked without the bidder gives `unknown [microCompany]` for both bonds, but
`known false` for the Head's waivers. An increase asked without its history gives
`unknown [earlierIncreases]` and never names the earlier decreases (reg-81.10).

Missing amounts take one value from each stretch between the points the model compares them
with. For variations the 20% point moves with the contract value, so the candidates are computed
from the stated facts. `bond_cover` and `variation_cover` prove the candidates stand for every
completion. The generic `Completions.sound` in `Semantics/Answer.lean` then gives `bond_sound`
and `variation_sound` for all amounts: when the answer is
`known a`, every completion gives `a`. `bond_agrees` and `variation_agrees` prove that with every
fact stated the answer is the model's. Relevance (each named fact can change the answer; each
fact left out cannot change any candidate's answer) is proved by `decide +kernel` over finite
domains of 2,025 and 450 inputs. A fact can be reported missing only if the model has a field for
it: the tender method (law-8bis.1) and the Law's SME route (law-14.1) have none yet.

Soundness, agreement and relevance are proved once, for any model, in `Semantics/Answer.lean`.
A new model supplies a `Completions` record (how partial facts are completed) and a proof that
its candidates cover every completion; the three guarantees then follow in a line each.

### The query layer

`Semantics/Query.lean` answers who approves, how long and how much from any norm's typed fields
(steps, periods, amounts), without a new model. Every answer carries the norm's id and the spans
it rests on (`chain_cites_own`, `period_cites_own`, `amount_cites_own`), and a field the norm does
not record gives `notRecorded` or `unknown`, never a default. Twelve whole-pack checks run over all
789 norms, each with a pinned result:

| Check | Result | Meaning |
|---|---|---|
| `party_steps`, `reasoned_steps`, `instrument_steps` | `[]` | no approval or decision by a bidder or contractor, every consent is by one; only recommendations and decisions are reasoned; the provision itself takes no step |
| `period_figures`, `amount_figures` | `[]` | a figure is 0 exactly when its bound is unstated; no figured period without a unit |
| `kind_actor`, `instrument_kinds` | `[]` | no Article 1 authority holds a permission, no party holds a power; a norm addressed to the instrument only defines or scopes |
| `other_approvers` | 6 norms | approvals by bodies the law names but Article 1 does not define (Supreme Judicial Council, the Amir …) |
| `step_order` | law-37.2 | its two steps run in parallel, which a step list cannot say |
| `period_starts` | 9 norms | figured periods with no recorded start: eight because the text names none; reg-17.4 is a data fault (PLAN #14) |
| `percent_le_100` | reg-102.8 | 200% of the fee («ضعف»): correct, the rule is too strong for it |
| `minister_acts` | 19 norms | every norm where the Minister approves, decides or holds a power |

Typed content read by some theorem: 270 norms (was 24), pinned by `coverage_count`. These checks
test consistency and the encoding rules, not the content's meaning.

## Benchmark against direct reading

`bench/` holds a pre-registered benchmark (`PREREGISTRATION.md`): 43 questions, 30 in the
modelled areas, with a key written from the law text before either arm ran. Arm A answered
through the Lean models; arm B read the text. On modelled items A got 19 of 30 (63%) with no wrong
answer and 11 abstentions; B got 30 of 30. Outside the models A abstained on all 13. The key,
arm B and the adjudicator are the same model family, so B's score measures agreement, not
correctness. Five of A's eleven modelled abstentions need only a way to read the approval steps
and periods the norms already record (`PLAN.md` #9). Details in [`bench/RESULTS.md`](../bench/RESULTS.md).

## Answer key for the auditor's evals

`Eval/Cases.lean` is the answer key for the rulebook-audit eval set
`mof_procurement_auditor/evals/datasets/rulebook_audit/lean_oracle/`: six synthetic tenders,
46 labelled checks. Each tender plants a trap that a model above settles:

| Case | Trap | Theorem |
|---|---|---|
| `lean-en-maintenance-waiver` | the Head waives the performance bond for warranty and maintenance (allowed) | `caseA` |
| `lean-ar-maintenance-both-waived` | the same waiver applied to the tender bond (not allowed) | `caseB` |
| `lean-en-supply-band` | QAR 750,000 supply: tender bond waived for all, performance bond from all, storage for 45 days | `caseC` |
| `lean-ar-supply-band-correct` | per-item bonds at exactly 5%; micro companies exempt from both bonds | `caseD` |
| `lean-en-services-variations` | +30% "in urgent cases" on a services contract; 15% fine cap; 25 working days for a foreign contractor | `caseE` |
| `lean-ar-construction-variations` | a 90-day tender bond; validity extension of 30 days; the construction route above 20% | `caseF_bond`, `thirty_days_exceed_ext`, `caseF_variations` |

28 of the 46 rows name a theorem in their `notes`. The theorems prove the arithmetic,
thresholds and powers a row rests on. They do not prove that the tender text says what the row
says it says, or that the pack rule's wording matches the norm. The labels are synthetic, not
reviewed by a procurement SME.

## Drafting candidates

Raised by the encoders and readers. None has been reviewed by a lawyer. Each is a question for
one, not a finding. The full list, from all 161 articles, is in [`docs/DRAFTING.md`](DRAFTING.md),
grouped as: the Regulation against the Law (20 points), cross-references that may point at the
wrong place, inconsistencies inside an instrument, gaps (no deadline, no ceiling, no one named),
typos in the Arabic, and the English against the Arabic. The ones most worth a lawyer's time:

- **Reg 68 ¶1** lets the Competent Department contract by practice or direct agreement on value
  alone, with no Committee and no Head, which the Law's Arts. 2, 6, 8 and 9 do not obviously allow.
- **Reg 66 ¶1.1–1.2 and Reg 63 ¶1** drop the Law's qualifier that the case "cannot bear tender
  procedures", widening direct agreement and practice for urgent cases.
- **Reg 108 bis ¶1** exempts micro companies from both bonds by the text alone, where Law 14 needs
  a Head's decision and a Qatar Development Bank undertaking.
- **Reg 91 ¶2** forbids "in all cases" a sale below the basic value that Law 28 ¶1 allows.
- **Reg 52** gives a grievance only to the sanctioned bidder, where Law 12 ¶3 gives one to any
  interested party; and **Reg 45–46** lag Law 35 as amended in 2024.
- **Law 26 ¶4** cites Art. 29 ¶2 where Art. 28 ¶1 seems meant.

From the pilot:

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
- **The checks make an encoding complete, not right.** Coverage and markers prove that every
  provision is quoted and every modal verb is placed. They don't prove a norm is read rightly: the
  second reading does that, and it measures agreement between readers.
- **Extraction is code.** Paragraph boundaries come from PDF geometry; references come from
  patterns. The kernel checks what was extracted, not what was missed. Paragraph references
  are extracted from the Arabic only, because the English runs paragraphs together. Encoding
  found one cut (Reg Art. 10, split mid-sentence; fixed in `ingest.py`). The English of Reg 97 and
  Reg 99 ¶1.5 carries the next article's heading.
- **Schema gaps still open**, each worked around and noted in the norm: lists of required
  contents (the items of an announcement, a bid, a contract) are encoded one duty per item;
  conditions cannot mix "all" and "any"; steps cannot carry their own conditions; there is no edge
  kind for "gates", no "purpose" field, and no "delegation" kind for «وتُحدد اللائحة…» (encoded as a
  Council of Ministers duty). The marker check does not know «إلا إذا», «دون الإخلال», «يُستثنى»,
  «فيما لم يرد» or «يمكن», and it forces an edge for a concessive «على الرغم من» or a «مع مراعاة» that
  means "taking into account"; such edges point at `"words"`.
- **Edges to whole articles.** 11 edges still target an article key: ten because the text names
  the whole article («المادة السابقة», «حكم المادة (32)»), and law-18.3 because Reg 82, the
  article its delegation points at, has no norm on scope. "Implementation" edges from a Law
  delegation to the Regulation provisions that carry it out are a map, not stated by the text.
- No public holidays. Variations are modelled by value, not duration.
- **The figure gate is pattern code, not the kernel.** `pipeline/figures.py` reads each figure,
  comparator and unit from the quoted words, with at most four words of context before the span
  and three after for the comparator and unit; the figure itself must be in the quote. Eight
  figures stated by reference are pinned to the source figure the gate reads instead; three it
  cannot read are pinned with their reason (a comparator shared by two figures in Reg 41, two
  implied 100% guarantees). It found two bounds that disagreed with their words (reg-95.3,
  reg-102.5), and no wrong number or unit. It checks the figures norms record, not that every
  figure in the text is recorded: Reg 29 ¶3's sixty days is not.

## Next steps

The current plan, with status, is [`PLAN.md`](PLAN.md). In short:

1. Have a procurement lawyer review the three corrections, the bond gap and `docs/DRAFTING.md`,
   starting with section 1 (the Regulation against the Law).
2. Close the open schema gaps (content lists, mixed all/any, a delegation kind) and teach the
   marker check the phrases above, then re-encode the norms that worked around them.
3. Answer from what the norms already record (approval steps, periods, actors) before building
   new semantics: the benchmark did not justify widening the models ([`bench/RESULTS.md`](../bench/RESULTS.md)).
4. Settle the sweep findings: funds under Reg 81 ¶1, the bond exceptions linked to one statement
   of the duty only, and the bond base in reg-27.8 and reg-54.5.
5. The Regulation (last amended 2022) lags Law 17/2024 in places, such as Reg 45–46 against
   Law 35: a question for a lawyer. The text itself is already consolidated.

## Credits

The method borrows from two public projects. This is independent work from the Qatari sources.

- [`richardsondx/lean-canadian-law`](https://github.com/richardsondx/lean-canadian-law): law as
  generated structural data, a provision tree before any interpretation, exact fault lists
  proved by `decide`, positions instead of searches, and a second reading with fix cycles.
- Lexifina, [*Formalizing the US tax code*](https://lexifina.com/blog/formalizing-the-us-tax-code)
  and [`lexifina/global-law`](https://github.com/lexifina/global-law/tree/main/lean-proofs):
  drafting faults as kernel-checked certificates, and arithmetic modelled with theorems.
