# QPLean benchmark: pre-registration

Written 9 Dec 2026, before either arm has run. This is item 5 of `PLAN.md`.

## Question

Bommarito's "Compiling the Law" (Dec 2026) found that answering questions through compiled rules
scored 68%, against 93% for an LLM reading the statute directly. Most of the gap came from the
compiled side answering "depends" or not answering at all. This benchmark tests whether QPLean
has the same problem, on Qatar's Law No. 24 of 2015 Regulating Tenders and Auctions and its
Executive Regulation (Council of Ministers Decision No. 16 of 2019).

## Materials

| File | What it is |
|---|---|
| `questions.jsonl` | 43 questions: `id`, `lang`, `area`, `question`, `answer_format` |
| `key.jsonl` | the answer key: answer, `depends_on`, `answers_by_case`, citations with Arabic quotes, reasoning, confidence, note |
| `context/law.md`, `context/reg.md` | the law text arm B may read, built by `make_context.py` from `law/text.json` |
| `make_context.py` | builds `context/`: all of the Law's body, the Regulation's definitions, and every Regulation chapter that contains a cited article, each in full |

Composition:

| | modelled | outside | total |
|---|---|---|---|
| questions | 30 | 13 | 43 |
| in Arabic | 8 | 3 | 11 |
| key is "depends on a fact" | 5 | 1 | 6 |
| key confidence low / medium / high | 1 / 3 / 26 | 0 / 3 / 10 | 1 / 6 / 36 |

"Modelled" means the areas QPLean's models cover: tender and performance bonds, waivers and
exemptions, bond validity against bid validity and award timing, contract variations, delay
fines, storage charges for rejected items, and working against calendar days. "Outside" covers
method selection, committee quorum and voting, award rules, grievances and announcement periods.

### How the key was written

The key was written from `law/text.json` only: the Arabic, which is authoritative, with the
English as an aid. The writer also read `PLAN.md` and `pipeline/sources.py`. They did not read
`lean/`, `law/norms/`, `law/reviews/`, `law/DRAFTING.md`, `README.md`, `TECHNICAL.md`, or the
auditor eval set. Every `arabic_quote` in the key was checked by script to be a verbatim
substring of the cited paragraph (or item) in `text.json`.

**Exposure incident, disclosed.** While the text was being dumped, a helper script in a shared
scratch folder had been overwritten by another process. For one command it printed a list of
QPLean's extracted figures: article, number, unit and comparator, such as
`reg-18.2 ¶1 5 percent atMost | بما لا يجاوز (5%) ...`. The writer saw that list once. It holds
the figures and comparators the text states, and none of the benchmark's answers. Every figure
in the key was then read again from `text.json`, and the key's reasoning rests only on the
quoted Arabic.

## Arms

Both arms get each question's `id`, `lang`, `question` and `answer_format` only. The runner strips
`area` so it cannot steer abstention. Neither arm may read `key.jsonl`, this file's hash table
aside, or the other arm's answers.

**Arm A (QPLean).** Arm A answers through QPLean's Lean models. It may read `lean/`, `law/norms/`,
`README.md`, `TECHNICAL.md` and `law/DRAFTING.md`, and it may build and run the models
(`lake build`, `#eval`, `decide`). An answer must come from what the models compute or prove. If no
model covers the question, or the models can't give a definite answer for the stated facts, arm A
abstains, or answers "depends on X" where a model names the missing fact. Arm A may not read
`law/text.json`, the PDFs, or `bench/context/` to fill gaps. It records, for each answer, the Lean
definition or theorem it used.

**Arm B (direct reading).** Arm B reads only `bench/questions.jsonl` (stripped as above) and
`bench/context/*.md`: no repository, no web, no QPLean. It answers from the text and may abstain.

## Shared assumptions given to both arms

1. The text is the consolidated text as given (Law 24/2015 as amended; Regulation 16/2019 as
   amended by Council of Ministers Decision 11/2022). Where the Arabic and English differ, the
   Arabic governs.
2. Nothing else applies unless the question says so: no circulars, Department controls, Prime
   Minister ceilings, or contract terms.
3. The working week is Sunday to Thursday, with no public holidays unless stated.
4. A fact the question does not state is unknown. If the answer turns on it, answer
   "depends on <fact>" and give the answer for each value of that fact.

## Answer submission

Each arm writes `bench/answers_<arm>.jsonl`, one line per question:

```json
{"id": "q01", "abstain": false, "answer": 170000, "depends_on": null, "answers_by_case": null,
 "basis": "free text: Lean name (arm A) or article/paragraph (arm B)"}
```

Answer conventions, applied before scoring:

- **yes/no**: case-insensitive; نعم = yes, لا = no.
- **Numbers**: exact, no tolerance; thousands separators ignored. Where a unit is asked for,
  it must match: `days` (calendar) and `working days` are different answers.
- **Lists** (bonds, option letters): compared as sets, order ignored. An empty list is a real
  answer, not an abstention.
- **Dates**: ISO `YYYY-MM-DD`.
- **Categories** (q41): the Arabic and English for the same category are equal (مرفوض ضمنياً =
  implicitly rejected).
- **Compound answers** (q34): every part must match.

## Scoring rule

Each answer is scored **correct**, **wrong** or **abstained**.

- **Key gives a definite answer.** The answer is correct if it matches the key. A "depends on X"
  answer is wrong; it is also counted in a separate tally of unneeded "depends" answers. An
  abstention is abstained, and is not correct.
- **Key depends on a fact.** The answer is correct only if (a) it says "depends", (b) the fact it
  names is the key's `depends_on` fact or an equivalent one, and (c) the answer for every case
  matches `answers_by_case`. A definite answer is wrong, even if it matches one case. An
  abstention is abstained.
- An answer that can't be parsed, or that is missing, counts as abstained.

Whether a "depends" fact is equivalent is decided by the adjudicator (below), not by the arm.

### What is reported, per arm

- **Accuracy** = correct / number of items, with abstentions counted as not correct. Reported over
  all items, over modelled items, and over outside items.
- **Abstention rate** = abstained / items, on the same three splits.
- **Wrong rate** on the same splits, and the count of unneeded "depends" answers.
- **Accuracy when answering** = correct / (correct + wrong), as a secondary figure.
- Low-confidence key items (currently q30) are scored and also reported separately, on their own
  line. Every headline figure is also given with them excluded, as a sensitivity row.
- Results before and after adjudication are both reported.

### Decision (from `PLAN.md`)

The comparison that decides the next step is accuracy on **modelled** items, arm A against arm B.
If A is not better than B, QPLean stays an answer key and drafting-review tool and the models are
not widened (PLAN #6). If A beats B, the models are widened chapter by chapter, starting with method
selection. Results on outside items measure whether A abstains honestly. On those items an abstention
is the expected behaviour for A, but it still scores as not correct.

## Adjudication

An item goes to adjudication when an arm's answer differs from the key, or when a "depends" fact needs
an equivalence ruling.

1. A fresh reader adjudicates. This is an agent or person who has not written the key, run either arm,
   or seen either arm's reasoning.
2. The adjudicator gets the question, the competing answers with their labels removed and in random
   order (the key's answer and the arm's answer; if both arms disagree with the key differently, all
   three), and `law/text.json` or the official PDFs. They do not get QPLean's models or norms.
3. The adjudicator rules one of the following:
   - **key right**: the arm stays wrong;
   - **arm right**: the key is corrected;
   - **both defensible**: the text supports both. The item becomes low-confidence, and both answers
     score as correct;
   - **neither**: the key is corrected to the adjudicator's answer, and both arms are rescored.
4. Each ruling is logged in `bench/CORRECTIONS.md`: item id, old key answer, new key answer or ruling,
   the adjudicator's reasoning with Arabic quotes, who adjudicated, and the date. A corrected key is
   saved as a new file, `key.v2.jsonl` and so on, with its sha256 in the log. `key.jsonl` itself is
   never edited.
5. A correction applies to both arms. One ruling per item covers every arm that gave the same answer.
6. A question may be **voided** only if its facts are defective, meaning a careful reader could not tell
   what was asked. Voiding is logged the same way. Voided items are listed and taken out of every
   denominator.

## Hashes (sha256, `shasum -a 256`)

Computed once all four files were final, before either arm ran.

| File | sha256 |
|---|---|
| `questions.jsonl` | `281a1265e0017abe8fdb16d3c8b8ccaab4c8f25e4026642fb414f1441843d68f` |
| `key.jsonl` | `a78051bbdd59f5730b974e01509d73b1ee06ed04215f98df9858fb2ac16c35d1` |
| `context/law.md` | `ffcd6d3a578fe0f991bb518b2337de92d91c97b8555352c676f3e1878cccf765` |
| `context/reg.md` | `449feb26d5f606400dff8a102aac51c8e63c0c53a7401edac49442cd86b5cc79` |
