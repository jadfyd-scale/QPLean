# QPLean

**Qatar's procurement law, as code a computer can check.**

Law No. 24 of 2015 on Tenders and Auctions and its Executive Regulation, written as precise
rules. Every rule quotes the official Arabic word for word, and the Lean 4 proof checker
verifies the whole set. Ask who must approve a contract change, by when, and above what amount:
the answer points back to the exact words of the law.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/stats-dark.svg">
  <img alt="161 articles, 789 rules, 100% of sentences covered by a rule, 0 sorry" src="docs/assets/stats-light.svg" width="100%">
</picture>

## How it works

The law goes through five levels, from the PDF to a proof. Each level is built from the one
before it and checked against it. On the right, one sentence of the Regulation makes the whole
trip.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/levels-dark.svg">
  <img alt="Five levels: 0 Sources, 1 Text, 2 Rules, 3 Models, 4 Theorems, with Regulation Article 81 ¶1.4 shown at each level" src="docs/assets/levels-light.svg" width="100%">
</picture>

Edit the rule so "more than" reads "at least", or 50M reads 5M, and the build fails and names
the rule. [Follow the sentence step by step →](docs/GUIDE.md#one-sentence-of-the-law-through-every-level)

## The library, declaration by declaration

Every dot is a Lean declaration and every line means "uses". Depth runs from the types at the top
down to the theorems that rest on them. Each provision, rule and link is its own declaration: the
sky block is the 567 provisions and the teal block below it the 789 rules, both in the order of
the law; under them, the 675 links, each below the rules it joins. Of the 207 theorems, 169 rest on the
law; 35 are helper lemmas and 3 generic graph lemmas. 26 rules are read by name by some theorem,
and the whole-pack checks read all 789. [THEOREMS](docs/THEOREMS.md) lists each theorem with the
rules and articles it rests on.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/declmap-dark.svg">
  <img alt="Declaration map: 2,559 Lean declarations, 169 law theorems, in four columns (Core types, text and rules, models, checks and answers), ranked by dependency depth from 0 to 13" src="docs/assets/declmap-light.svg" width="100%">
</picture>

A line is drawn only when no longer chain already implies it, so a rule shows a line to `Norm`
and to each provision it quotes, not to every type a Norm contains. The map and the theorem list
are drawn from the compiled library, not by hand, and CI fails if they fall out of date:

```sh
lake env lean --run docs/assets/DeclMap.lean > docs/assets/declmap.json   # after lake build
python3 pipeline/theorems.py            # docs/THEOREMS.md; --check fails on a model theorem with no rule
python3 docs/assets/declmap.py          # the map, light and dark
```

## What Lean proves, and what it can't

| Lean proves | Still needs a person |
|---|---|
| Every rule quotes words that are really in the law | That each sentence was understood correctly: AI readers wrote the rules, and a second reader checked them |
| No sentence is left without a rule, and every "must", "may" and "except" is accounted for | A lawyer's review: none has read it yet |
| The rules and models combine the way the theorems say | Models for the whole law: today bonds, deadlines, fines and contract changes |

New to Lean? [How to read a theorem](docs/GUIDE.md#how-to-read-a-theorem) starts from scratch.

## What it found

- **Three false theorems in an earlier model**, built from the rule pack instead of the law. The
  Head *can* waive the performance bond (Reg 21 ¶5). A cut of more than 20% is the Government
  Body's call, not the Head's (Reg 81 ¶3). Increases and decreases are never netted (Reg 81 ¶5).
- **A gap of up to 19 days in tender bonds.** The 120-day minimum can run out before the
  performance bond is due, which can be as late as day 139.
- **Drafting questions for a lawyer**: where the Regulation may go beyond the Law, wrong
  cross-references, gaps, and English that differs from the Arabic
  ([DRAFTING](docs/DRAFTING.md)).
- **A benchmark.** On 30 questions the models cover, answering through Lean got 19 right,
  none wrong, and said "I don't know" to the rest. Reading the text directly got all 30. The
  value is answers that cite their source and never guess, not more answers
  ([results](bench/RESULTS.md)).

## What it's for

- **Auditing a tender** before publication, each finding citing the article and paragraph.
- **Answer keys for AI**: proved answers to test a procurement auditor against.
- **Legal and drafting review**, each point tied to the text.
- **Testing an amendment**: change a figure and see every rule and model it touches.
- **Checking the English** against the Arabic. In Reg 81 ¶1.4 the English counts decreases too; the Arabic counts increases only.

## Quick start

Needs [Lean 4](https://lean-lang.org/install/) (the toolchain is pinned), Python 3, and
[uv](https://docs.astral.sh/uv/) for the ingest.

```sh
lake build                                        # Lean proves everything (about 3 minutes)
lake env lean examples/TwoCases.lean              # two worked cases: change a number, watch it fail
python3 pipeline/show.py reg-81                   # an article, Arabic and English, as the pipeline cut it
python3 pipeline/check_norms.py                   # check the rule files against the text (seconds)
python3 pipeline/gen_lean.py                      # rules → Lean
uv run --with pymupdf python pipeline/ingest.py   # PDFs → law/text.json
```

## Layout

```
sources/     the four official PDFs, Arabic and English
pipeline/    Python: PDFs → text, rule checks, Lean generation
law/         text.json (the provisions), norms/ (the rules), reviews/ (second readings)
QPLean/      the Lean library: Core/ and Semantics/ by hand, Gen/ generated
examples/    worked cases to run and edit
bench/       the pre-registered benchmark (its files name the paths from before the repo moved)
docs/        the guide, technical notes, plan, drafting questions, encoding guide
```

## Read more

- [**Guide**](docs/GUIDE.md): one sentence through every level, how to read a theorem, the kinds of theorems
- [**Technical notes**](docs/TECHNICAL.md): the pipeline, every check and its result, the second readings, open gaps
- [**Plan**](docs/PLAN.md): what's next, with status
- [**Drafting questions**](docs/DRAFTING.md): for a lawyer
- [**Theorems**](docs/THEOREMS.md): every theorem, with the rules and articles it rests on
- [**Encoding guide**](docs/ENCODING.md): how to write and review rules
- [**Related work**](docs/RESEARCH.md): 2026 work on compiling law, and what it means for QPLean
- [**Examples**](examples/): worked cases (the Minister threshold, the bond gap, exemptions, "unknown" answers)
