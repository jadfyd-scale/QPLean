# Benchmark results

Run 9 Dec 2026, under `PREREGISTRATION.md`. The registered hashes of `questions.jsonl`, `key.jsonl`
and `context/*.md` were checked unchanged after both arms ran. No key corrections, no voided items
(`CORRECTIONS.md`). Scores are by `python3 score.py answers_<arm>.jsonl --rulings rulings.json`;
before and after adjudication they are the same.

## Headline

| | Arm A: through QPLean's Lean models | Arm B: direct reading of the text |
|---|---|---|
| **Modelled items (30)**: correct | **19 (63%)** | **30 (100%)** |
| wrong | 0 | 0 |
| abstained | 11 (37%) | 0 |
| **Outside items (13)**: correct | 0 | 13 (100%) |
| abstained | 13 (100%) | 0 |
| **All 43**: correct | 19 (44%) | 43 (100%) |
| accuracy when answering | 100% (19/19) | 100% (43/43) |
| unneeded "depends" | 0 | 0 |

Excluding the one low-confidence key item (q30) changes nothing material: A 19/29 (66%), B 29/29 on
modelled items.

Arm A answered all three "depends" items it reached (q10, q21, q25) correctly. It abstained on
everything outside the models, as it should.

## Decision, as pre-registered

On modelled items, A (63%) is not better than B (100%). By the rule in `PLAN.md`, the models are not
widened chapter by chapter (#6). QPLean stays an answer key and a drafting-review tool.

This is the post's pattern, almost to the number: compiled 68% against direct reading 93% there,
63% against 100% here on the modelled items, and the whole gap is abstention, not error. Neither arm
gave a wrong answer.

## How to read it

- **B's 100% measures agreement, not correctness.** The key writer, arm B and the adjudicator are
  the same model family reading the same text. They agree with one another; no lawyer has checked
  the key. A's 19 answers agree with that key too, from a different route (models built from
  hand-encoded norms with a second reading), which is some independent support for those 19.
- **The benchmark has a ceiling.** With B at 100%, A could at best tie. Questions where direct
  reading fails (long chains of exceptions, arithmetic over change-order histories, the bond-gap
  timeline) would be needed to show what A adds; none of the 43 needed them badly enough to trip B.
- **What A has that B doesn't** is not in this table: every answer names the Lean definition and
  the norm, the figures are pinned to the Arabic (now also by the figure gate), and A says
  "I don't know" instead of guessing.

## Why A abstained on 11 modelled items

| Cause | Items | What would close it |
|---|---|---|
| The rule is in the norms as typed fields (approval steps, periods), but no model reads them | q05, q23, q27, q28, q29 | a query layer over the norms' typed fields (steps, periods, actors), not new models |
| The decisive fact is a condition, stored only as quoted text (timing "before tendering", the envelope system, the announced validity) | q04, q12, q30 | typed conditions (PLAN #6) |
| A known exception the bonds model doesn't apply (`not_yet_modelled`: law-8bis.1, law-14.1) | q06, q11 | add the tender method and the Law 14 SME route to the bonds model |
| Not modelled at all (release of the performance bond at provisional handover) | q16 | a new rule in the bonds model |

Five of the eleven need no new semantics, only a way to read what the norms already record.

## Files

| File | sha256 |
|---|---|
| `answers_A.jsonl` | `35fb4a33770446f8a231cc3779f61cc6729313bc8328999f4b0ee8858b947a63` |
| `answers_B.jsonl` | `bd988b413d5d9d30cb7a46cdc324f18536ed44b5eb84fa8fabcf12d8c0e0cee7` |
| `adjudication.json` | `d00e87fe760cd6fb393faba13038b7dcc2acc2730b992bd734cc3aac3b865699` |

`arm_a_src/` holds arm A's Lean evaluations (`Bench.lean`) and the script that wrote its answers.
`key_src/build_key.py` is the script that built the key and checked every Arabic quote against
`text.json`.
