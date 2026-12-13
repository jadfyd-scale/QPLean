# Related work, and what it means for QPLean

Written 10 Dec 2026, after a second look at the benchmark (`bench/RESULTS.md`). Most sources are
2026 preprints; where only the abstract could be read, the entry says so. Figures are the authors'
own.

## What prompted it: four of arm A's "I don't know"s were the agent, not Lean

The benchmark reports arm A at 19 right, 0 wrong, 11 abstained on modelled items. Of the 11, seven
had no model to call (q05, q27, q28, q29, q12, q16, q30). The other four had one, and the
three-valued front end (`Semantics/Partial.lean`), given only the facts each question states,
answers them definitely and wrongly:

| Item | Front end | Key | What the model does not read |
|---|---|---|---|
| q04 | `bondAsk .headMayWaiveTender` = `known true` | no | "before tendering" (reg-18.4): in the norm's quote and note, not in `headMayWaiveTender` |
| q06 | `bondAsk .tenderBond` = `known true` | no tender bond | the tender method: no tender bond in a Practice (law-8bis.1) |
| q11 | `bondAsk .headMayWaivePerf` = `known false` | depends on a QDB pledge | the Law's SME route (law-14.1) |
| q23 | `variationAsk` = `known (some [head])` | Head, Committee, contractor | the warranty-period route (reg-81.3) |

`bond_sound` holds, but it is relative to the model's facts: `known` means every completion of the
facts the model has agrees, not every case the law covers. The arm A agent abstained because it
read `not_yet_modelled` (q06, q11), a field comment (q04) and a "not modelled" note (q23). A
pipeline taking the front end at its word would have scored about 19 right and 4 wrong.

To reproduce (`lake env lean <file>`):

```lean
import QPLean
open QP.Semantics QP.Semantics.Partial
#eval bondAsk .headMayWaiveTender { value := some 420000, subject := some .other }                        -- q04
#eval bondAsk .tenderBond { value := some 2000000, subject := some .warrantyMaintenance, competition := some false, headWaivedTender := some false, headWaivedPerf := some false }  -- q06
#eval bondAsk .headMayWaivePerf { value := some 12000000, subject := some .other }                        -- q11
#eval variationAsk { value := some 6000000, construction := some true, earlierUp := some 0, earlierDown := some 0, amount := some 300000, up := some true }  -- q23
```

## 1. The post QPLean answers

**Bommarito, "what it would mean to compile the law"** (blog, 7 Dec 2026), read in full.
<https://michaelbommarito.com/blog/compiling-the-law/>

- Levels L0 to L4: official source; outline and cross-references; typed amounts, dates and
  definitions; executable rules with solver checks; facts, judgment and legal weight (no compiler).
- Pilot: 319 model-written cases over 58 sections of US Title 3. Compiled rules matched the key
  218/319 (68.3%), direct reading 297/319 (93.1%). Both arms gave 5 wrong answers; the gap is
  compiled "depends" (67) and no answer (29). His pre-registered bet, that requiring compiled and
  direct to agree would cut wrong answers, failed.
- Tooling: his own Rust stack (SAT/SMT, a small Lean-core kernel), SMT-LIB. A compiler gate rejects
  any predicate whose quoted phrase is not in the statute.
- A $3,000 threshold encoded at 100× passed an LLM review and every formal check; only a boundary
  test caught it.
- Targets: official versioned sources; open, lawyer-reviewed rule libraries with boundary tests;
  `unknown` as a first-class answer; contestability at L4.
- "A green build checks internal consistency, while leaving faithfulness to the statute untested."

QPLean already has the first three targets except the lawyer review (PLAN #8).

## 2. Omitted exceptions: the open problem

**Vernie & Grabmair, "By Their Fruits You Will Know Them: Comparing Formalizations of Law by the
Decisions They Encode"** (EMNLP 2026). Abstract only; the PDF did not extract.
<https://aclanthology.org/2026.emnlp-main.2011/>

- Nine frontier LLMs formalize ten EU provisions. Formalizations are matched node by node, given a
  shared interface, and a SAT solver lists every input on which two disagree; those inputs are
  written up as scenarios for legal experts.
- Behavioural disagreement is essentially uncorrelated with structural similarity.

**Ulizko et al., "Proof-Carrying Neuro-Symbolic Reasoning for Non-Monotonic Legal Decision Support
with LLMs"** (Big Data and Cognitive Computing 10(9) 295, Sept 2026).
<https://www.mdpi.com/2504-2289/10/9/295>

- The LLM extracts facts, defeasible rules, defeaters and priorities; a deterministic argumentation
  engine decides, with proof graphs. 99.3% on gold formalizations; 86.7% with GPT-4o extraction
  against 75.8% for a direct LLM.
- The reasoner cannot infer an exception that was never extracted; only schema checks and expert
  review guard against it.

**Bae, "Grading Executable Legal Rules Against Independent Records: Transitional Provisions and
Korean SME Status"** (LexTemporis, arXiv 2611.24055, Nov 2026).
<https://arxiv.org/abs/2611.24055>

- LLM-written Python rules graded against 10,901 firm-years of firms' own disclosures, not an
  author-written key. Reference rule agrees 89.1%.
- The largest omission (related-firm independence) was missed by the property checks and found by
  hand-classifying a sample of disagreements.

**Wang et al., "Know Your Limits: On the Faithfulness of LLMs as Solvers and Autoformalizers in
Legal Reasoning"** (arXiv 2606.16118, June 2026; ICML AI4Law workshop).
<https://arxiv.org/abs/2606.16118>

- ContractNLI under strict entailment. The Z3 arm says "neutral" when a premise is missing, but the
  autoformalizer injects unstated assumptions, and LLMs report labels the solver did not produce
  ("scope laundering") 15–52% of the time.

## 3. Where compiled rules beat direct reading

**Simpson, Kozak, Doake, "Confidently Wrong: Exception Chain Collapse in Frontier LLM Rule
Evaluation"** (arXiv 2607.23386, July 2026). Vendor paper; the vendor wrote the fixtures.
<https://arxiv.org/abs/2607.23386>

- 225 scenarios of nested "required UNLESS B, UNLESS C overrides B" rules. Frontier LLMs fail on
  three-level chains (some scenarios 0/70 over 10 runs) and drift between model versions; two-level
  rules scored 100%. The SMT engine scored 100%, and 94.8% on nine LegalBench tasks.
- Missing facts are not tested.

**Han, Takashima, Wei, Li, Genesereth, "Law And Order: Tax Law Autoformalization"** (arXiv
2610.02792, Oct 2026). HTML partly read.
<https://arxiv.org/abs/2610.02792>

- An LLM writes **Lean 4** functions for each cell of US tax forms from the IRS instructions, then
  repairs them against OpenTaxSolver returns (up to 20 rounds). 100% on 51 held-out CPA-written
  returns, against 66% for the best LLM directly. About 26 forms, 1,019 cells.
- Correctness is agreement on tests, not proved equivalence; statutes are not formalized directly.

**Demir, "Commit or Abstain? System One Decision Models, LLMs, and Missing Legal Authority"**
(arXiv 2610.29961, Oct 2026). <https://arxiv.org/abs/2610.29961>

- On CaseHOLD with the right holding removed, generative LLMs still pick a holding 38–86% of the
  time. Report wrong-citation and false-abstention rates, not accuracy alone.

## 4. Pipelines that generate the encoding

| Work | Target | What it does | Status of the evidence |
|---|---|---|---|
| Ahmad et al., "Law to Code" (ICML 2026 AI for Law workshop) <https://icml.cc/virtual/2026/80583> | Catala | Graph of 6,867 German statutes; multi-agent LLM pipelines resolve references and translate each paragraph; 86 synthetic scenarios on part of the KStG | abstract only, no figures |
| Heydari & Leowald, "Closing the Loop: Formally Verified Law as a Reward Signal" (arXiv 2606.23913) <https://arxiv.org/abs/2606.23913> | Catala extension | Autoformalization, a verification kernel, explanations from proof traces, used as a training signal | abstract only |
| Yadamsuren, Platt, Diaz, IRC § 121 (arXiv 2511.11954) <https://arxiv.org/abs/2511.11954> | Prolog | GPT-4o/GPT-5 formalize one section; the Prolog model finds an inconsistency deterministically | abstract only |
| law-oracle <https://github.com/Tewf/law-oracle> | Catala + Z3 + Lean | Three-valued verdict ("not decided by the text" with a question for a jurist) | design only; no statute encoded yet |

Not found: any formalization of procurement law, or of Arabic-language law; any other use of Lean
for statutes beyond Law And Order (tax forms) and law-oracle (planned). Pre-registered benchmarks
are rare.

## 5. What this suggests for QPLean

1. **Find omitted exceptions by disagreement** (Vernie & Grabmair). Write a second, independent
   encoding of the bonds and variations rules, for instance generated from the norms, and compare
   it with the hand model over the finite domains by `decide`, as `Sweeps.lean` does. Each
   disagreement is a candidate missing exception or a question for `DRAFTING.md`. q06 and q11 would
   likely have shown up. Pair it with a scope check: no exception in the rule graph to a norm a
   question rests on that the model neither applies nor takes as a fact (the generalisation of
   `not_yet_modelled`).
2. **Close the four with facts, not prose**: tender method, SME/QDB pledge and stage (before or
   after tendering) in the bonds front end, missing → `unknown`; reg-81.3 in the variations model.
3. **A harder benchmark (PLAN #10)** built from what breaks direct reading: three or more levels of
   exception, arithmetic over change-order histories, the bond-gap timeline, and which version of
   the law applies (PLAN #7). Where possible, grade against independent records (LexTemporis), not
   a key written by the same model family.
4. **If the models are widened (PLAN #6)**, follow Law And Order: an LLM drafts typed conditions,
   the existing models and `Boundaries.lean` are the tests it must pass, and (1) catches what the
   tests miss.
