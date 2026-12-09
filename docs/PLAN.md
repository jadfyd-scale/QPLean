# QPLean: plan after "Compiling the Law"

Written 9 Dec 2026, after comparing QPLean with Michael Bommarito's
[Compiling the Law](https://michaelbommarito.com/blog/compiling-the-law/) (7 Dec 2026).

## Where we stand on the post's ladder

| Level | QPLean today |
|---|---|
| L0 official source | Official Arabic PDFs, consolidated as amended (Decree-Law 18/2018, Law 17/2024; CoM Decision 11/2022), with each article's amendments recorded. One point in time: no earlier versions. |
| L1 outline and cross-references | Done for all 161 articles; every check pins an exact result. |
| L2 typed amounts, dates, definitions | Done, but values and comparators are not checked against the words they quote. |
| L3 executable rules | Six hand-written models (bonds, bond gap, fines, variations, calendar, figures). The other norms are data. |
| L4 judgment | Out of scope; questions for a lawyer are in `docs/DRAFTING.md`. |

The post's warning: compiled rules scored 68% on its benchmark, against 93% for an LLM
reading the text directly. We have never run that comparison.

## Work, in order

| # | Gap | Work | Status |
|---|---|---|---|
| 1 | Figures not tied to their quote | A gate in `pipeline/` that reads the number and the comparator out of each amount and period span (Arabic digits, written numbers, تجاوز / لا يقل عن / لا يزيد على / أقل من …) and fails when they differ from `value`/`n` and `bound`. Fix the norms it catches. | done: `pipeline/figures.py`, run by `check_norms.py` and `gen_lean.py`; 108 figures, 0 faults; fixed reg-95.3 and reg-102.5 bounds |
| 2 | Ad hoc boundary tests | A boundary theorem for every threshold the models use: just below, at, just above (5%, 10%, 20%, 30%, 120/139 days, QAR 500k / 1M / 50M / 250M, working against calendar days). | done: `Semantics/Boundaries.lean`; every threshold agrees with the Arabic; the Minister first bites inside the 20% band at QAR 250,000,005 |
| 3 | No search for conflicts | Exhaustive sweeps over the modelled domains by `decide`: no fact pattern gets two contradicting answers, every pattern gets some answer, and the waiver/exemption outcomes are monotone where the law says so. | done: `Semantics/Sweeps.lean`, about 40 s of build; findings in #12 |
| 4 | No honest "unknown" | A three-valued front end (`yes` / `no` / `unknown`, with the missing fact named) over the bonds and variations models, so a missing fact never defaults to `false`. | done: `Semantics/Answer.lean` (generic: a new model instantiates `Completions`, soundness, agreement and relevance follow) and `Semantics/Partial.lean` (bonds, variations) |
| 5 | Never benchmarked against direct reading | A pre-registered benchmark in `bench/`: about 40 questions on the modelled areas plus some outside them; keys written from the law text with citations before either arm runs; arm A answers through the Lean models (or abstains), arm B reads the law text blind; disagreements adjudicated by a fresh reader. Report correct / wrong / abstained per arm. | done: `bench/RESULTS.md`. Modelled items: A 19/30 (63%, 0 wrong, 11 abstained), B 30/30 |
| 6 | Conditions are quoted text, not logic | Type the conditions of the norms the models use as predicates over facts, then generate the model guards from them instead of writing them by hand. Decide after #5: only worth it if arm A is competitive. | not pursued (decision below) |
| 7 | One version of the law | The text is already consolidated, and `text.json` records which instrument amended each article. Missing: the earlier versions, so a question about a tender run before an amendment can't be answered. Ingest the pre-amendment texts and date each norm. Separately, the Regulation (last amended 2022) still lags Law 17/2024 in places (Reg 45–46 vs Law 35): a drafting question, not an ingest task. | later |
| 9 | Arm A can't read what the norms already record | A query layer over the norms' typed fields (approval steps, periods, actors), so a question about who approves or how long is answered from the norm, with its span, without a new model. Five of A's eleven modelled abstentions (q05, q23, q27, q28, q29) need only this. | done: `Semantics/Query.lean` (cited reads of steps, periods, amounts; `notRecorded`/`unknown`, never a default) and 12 whole-pack checks; q05, q23, q27, q28, q29 answered and matching the key, post hoc (`bench/QUERY_LAYER.md`); typed content read by some theorem: 270 norms, was 24 |
| 10 | The benchmark has a ceiling | Direct reading scored 100%, so A could at best tie. A harder set (long exception chains, change-order histories, the bond-gap timeline) is needed to see whether the models add accuracy, not only provenance. | later |
| 11 | A figure no norm records | Reg 29 ¶3 «مدة الستين يوماً» (60 days), found by the figure gate's survey. Add it to the norm. | next |
| 12 | What the sweeps found | (a) The variations model gives the Head a ¶1 route without funds, though ¶1.2 makes funds a control for every ¶1 variation (2,320 patterns): decide and make the model consistent. (b) Each bond exception points at only one of the duty's two statements (law-13.1 / reg-18.1, law-13.2 / reg-21.2), so `exceptionsTo` on either alone is incomplete (pinned by the `duty_twins` check: 11 one-sided exceptions); and law-7.4, law-8bis.1 say «المنصوص عليها في هذا القانون», which read literally doesn't reach the Regulation's duty. (c) The Regulation has no norm of its own requiring the performance bond; its exemptions point at reg-21.2, the form of the bond. (d) reg-27.8 (technical-envelope-only tenders) and reg-54.5 (framework contracts, a fifth of the maximum) change the bond base and the bond checks ignore them. (e) Whether «الجهة الحكومية» in Reg 81 ¶3 acts through the Head. (b)'s literal reading and (e) go to `docs/DRAFTING.md` for a lawyer. | next |
| 13 | The structure of the law was invisible to Lean | Each provision, norm and link between norms is now its own declaration, so a rule depends on the provisions it quotes and a link on its two rules (`docs/assets/declmap-*.svg`). | done |
| 14 | reg-17.4's start | Its period's `from` holds "not stated; presumably …" instead of being empty (found by `period_starts`). Empty it and keep the note. | next |
| 15 | Elapsed time is not a fact | Add elapsed-days and working-days facts to `Partial.Fact`, so the query layer's `lateBy` can return `unknown` instead of `needs`. | later |
| 16 | `bench/arm_a_src/Bench.lean` calls `precedence norms` | It now needs `precedence links`. Pre-registered and outside the build, so left as is; change it before re-running arm A. | before a re-run |
| 8 | No lawyer has read it | Lawyer review of the three corrections, the bond gap and `docs/DRAFTING.md` §1. Stays the first item of `TECHNICAL.md` next steps. | waiting |

## Decision point

**Taken 9 Dec 2026** (`bench/RESULTS.md`): A was not better than B on modelled items (63% against
100%; the gap is all abstention, neither arm was wrong). So #6 is not pursued. QPLean stays an
answer key and a drafting-review tool; #9 is the cheap way to make it answer more without new models.

The rule, as registered:

After #5: if arm A is no better than arm B on the modelled questions, keep QPLean as an
answer key and drafting-review tool, and don't widen the models (#6). If it beats B, widen
the models chapter by chapter, starting with method selection (Law 4–8, Reg 59–68).
