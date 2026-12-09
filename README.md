# QPLean: Qatar's procurement law, as code a computer can check

QPLean turns Qatar's procurement law into precise rules that a computer checks. It covers Law
No. 24 of 2015 on Tenders and Auctions and its Executive Regulation. Every obligation,
permission, deadline and threshold is written down as a rule. Every rule is tied word for word
to the official Arabic. A proof checker, Lean 4, verifies the whole set.

The result is a version of the law you can compute with. You can ask who must approve a
contract change, by when, and above what amount. The answer points back to the exact words of
the law, and if a rule is wrong in certain ways, the build fails.

**Nobody needs to know Lean to read this page.** [How to read a theorem](#how-to-read-a-theorem)
explains the notation from scratch.

## In one minute

- **What is in it:** all 161 articles of the Law and the Regulation, written as 789 rules.
- **What the computer proves:**
  - every rule quotes words that are really in the law;
  - no sentence of the law is left without a rule;
  - every "must", "may" and "except" is accounted for;
  - the rules combine the way the theorems say: who approves what, and above which amount.
- **What it does not prove:** that each sentence was *understood* correctly. AI readers did
  that, and a second reader checked them. No lawyer has reviewed it yet.

## Five levels, from the PDF to the proof

QPLean is built in levels. Each level is more abstract than the one below and is checked
against it. Going up, you lose wording and gain the ability to compute. Going down, every
claim can be traced back to the words of the law.

```mermaid
flowchart BT
    L0["<b>Level 0 · The sources</b><br/>the official PDFs, Arabic and English"]
    L1["<b>Level 1 · Text</b><br/>every article split into paragraphs and items,<br/>every word numbered"]
    L2["<b>Level 2 · Rules (norms)</b><br/>each command as data: who, must or may,<br/>on what conditions, how long, how much"]
    L3["<b>Level 3 · Models</b><br/>small programs that apply the rules:<br/>bonds, deadlines, fines, contract changes"]
    L4["<b>Level 4 · Theorems</b><br/>statements about the rules and models,<br/>proved by Lean"]
    L0 --> L1 --> L2 --> L3 --> L4
```

| Level | What it is | Looks like | Where | Written by | What Lean checks |
|---|---|---|---|---|---|
| **0 · Sources** | the four official PDFs; the Arabic is the law | a page of the Regulation | `sources/` | the State | nothing: this is the ground truth |
| **1 · Text** | 161 articles cut into 567 provisions (paragraphs, items, definitions), each word given a number | "Reg Art. 81 ¶1 item 4, words 39–48" | `law/text.json`, `Gen/Text.lean` | `pipeline/ingest.py` | no article missing, numbering in order, every cross-reference points somewhere |
| **2 · Rules** | one record per command in the text: its kind (duty, power, prohibition…), who it binds, conditions, steps, periods, amounts, and links to the rules it overrides or yields to | a JSON record, then a Lean `def` | `law/norms/*.json`, `Gen/Norms.lean` | AI encoders, then independent readers | every quote is really in its article; every provision is quoted; every "must", "may" and "except" is covered; no chain of exceptions loops back |
| **3 · Models** | functions that compute with the rules' figures, such as "who must approve this change order?" | `def approvals (k : Contract) …` | `Semantics/*.lean` | by hand | every figure a model uses is read from a rule, never typed in |
| **4 · Theorems** | statements about levels 1–3, each with a proof | `theorem no_netting : … := by decide +kernel` | `Gen/Checks.lean`, `Semantics/`, `Eval/` | by hand, or generated | the proof itself, line by line, by Lean's kernel |

## One sentence of the law, through every level

This section follows a single sentence of the Regulation from the PDF to a theorem.

**Level 0, the source.** Regulation Art. 81 ¶1 lets the Head change a contract by up to 20%.
Item 4 adds:

> فإذا تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) خمسين مليون ريال وجب الحصول على موافقة الوزير
>
> *If the total upward adjustment exceeds QAR 50,000,000, the Minister's approval must be obtained.*

¶5 of the same article says how to count:

> ولا يجوز حساب نسبة صافي الأوامر التغييرية أو خصم التعديلات التي تمت بالتخفيض من التي تمت بالزيادة
>
> *The net of the change orders may not be computed, nor decreases deducted from increases.*

**Level 1, the text.** The ingest script finds this sentence in provision 463 of the provision
tree and numbers its words. From now on, "words 40 to 48 of provision 463" means
«تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) خمسين مليون ريال», and nothing else. To see any
article as the pipeline cut it, run `python3 pipeline/show.py reg-81`.

**Level 2, the rule.** An encoder reads the Arabic and writes the command down as data, quoting
the words it rests on (`law/norms/reg-081.json`, shortened):

```json
{
  "id": "reg-81.2",
  "kind": "duty",
  "actor": "head",
  "statement": "If the total upward adjustment exceeds QAR 50,000,000, the Minister's approval must be obtained.",
  "steps": [{"kind": "approval", "by": "minister", "quote": "موافقة الوزير"}],
  "amounts": [{"value": 50000000, "unit": "qar", "bound": "moreThan",
               "quote": "تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) خمسين مليون ريال"}]
}
```

The generator turns each quote into a **span**: a provision number, a first word and a length.
So the Lean version of the rule cannot quote words that the law does not contain
(`Gen/Norms.lean`, shortened):

```lean
def n_reg_81_2 : Norm :=
  { id := "reg-81.2", kind := .duty, actor := .head,
    steps   := [{ kind := .approval, by_ := .minister, span := ⟨463, 52, 2⟩ }],   -- «موافقة الوزير»
    amounts := [{ value := 50000000, unit := .qar, bound := .moreThan,
                  span := ⟨463, 40, 9⟩ }],   -- 9 words from word 40 of provision 463
    … }
```

**Level 3, the model.** The contract-changes model never types 50,000,000 itself. It reads the
figure from the rule:

```lean
def ministerAbove : Nat := amountOf n_reg_81_2      -- "the amount stated in rule reg-81.2"
```

The model is a function, `approvals`. Give it a contract, the change orders so far and a new
order, and it returns who must approve: `some [.head]`, `some [.head, .minister]`, or `none`
(no route: a new tender is needed). Following ¶5, it adds up the increases alone, without
subtracting the decreases.

**Level 4, the theorems.** Three theorems sit on this one sentence, each more general than the
last:

```lean
-- 1. A figure pin: the model's threshold is the rule's 50,000,000, "more than".
theorem fig_reg_81_2_amounts : n_reg_81_2.amounts.map Amount.fig = [(50000000, .qar, .moreThan)]

-- 2. A worked case: a QAR 400M contract, changed by +30M, then −10M, then +25M.
--    Net, that is 45M, under the threshold. The increases alone are 55M, over it.
theorem no_netting :
    let k  := Contract.mk 400000000 false false false
    let hs := [ChangeOrder.mk 30000000 true, ChangeOrder.mk 10000000 false]   -- +30M, −10M
    let c  := ChangeOrder.mk 25000000 true                                    -- then +25M
    30000000 + 25000000 - 10000000 ≤ ministerAbove ∧        -- the net is under 50M…
    approvals k hs c = some [.head, .minister]              -- …yet the Minister must approve

-- 3. A general law: once increases pass 50M, every later increase needs the Minister,
--    for every contract and every history of changes.
theorem minister_sticks (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)
    (hu : c.up = true) (hpast : upTotal hs > ministerAbove) (ha : approvals k hs c ≠ none) :
    needsMinister k hs c = true
```

(Proofs left out here; they follow `:=` in the source.) Suppose someone edits the rule file
and turns "more than" into "at least", or 50M into 5M. The first theorem stops compiling. That
names the rule, and so the edit is visible everywhere the figure is used.

## How to read a theorem

### Three words: proposition, theorem, proof

- A **proposition** is a statement that is either true or false. `2 + 2 = 4` is one.
  `ministerAbove = 50000000` is one. "Every increase after the first 50M needs the Minister" is
  one too, once it is written precisely.
- A **proof** is an argument that a proposition is true, written so that a machine can check
  every step.
- A **theorem** is a named proposition together with its proof. In Lean:

```lean
theorem  ministerAbove_eq  :  ministerAbove = 50000000  :=  by decide +kernel
--  ^ keyword   ^ its name    ^ the proposition           ^ the proof
```

If Lean accepts the file, every theorem in it is proved. If one proof fails, the build fails
and names the theorem. Nothing is taken on trust.

### Definitions are not theorems

A `def` *makes* something. It can be a rule (`def n_reg_81_2 : Norm := …`), a figure
(`def ministerAbove : Nat := …`) or a model (`def approvals … := …`). A `theorem` *claims*
something about what the defs made, and proves it. A def can be wrong without any error, just
as a spreadsheet formula can. Theorems are how its mistakes are caught.

### Anatomy of a general theorem

`minister_sticks` from above, read piece by piece:

```lean
theorem minister_sticks
    (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)   -- for ANY contract k, history hs and new order c,
    (hu : c.up = true)                                         -- IF c is an increase,
    (hpast : upTotal hs > ministerAbove)                       -- AND the earlier increases already exceed 50M,
    (ha : approvals k hs c ≠ none) :                           -- AND c is allowed at all,
    needsMinister k hs c = true                                -- THEN c needs the Minister.
```

- The names in brackets before the colon are the **inputs**. A theorem with inputs holds for
  every possible value of them, so this one covers infinitely many contracts, not a sample.
- Inputs with names like `hu` or `hpast` are **hypotheses**: conditions the theorem assumes.
- After the final colon comes the **conclusion**, what is proved under those conditions.

### Symbols

| Symbol | Read it as | Example |
|---|---|---|
| `∧` | and | `a ∧ b`: both hold |
| `∨` | or | `a ∨ b`: at least one holds |
| `¬` | not | `¬ Reach g a a`: a cannot reach itself |
| `→` | if … then | `p → q` |
| `↔` | exactly when | `p ↔ q`: each implies the other |
| `∀ x,` | for every x | `∀ a : Award, …` |
| `∃ x,` | there is some x | `∃ a : Award, …` |
| `=`, `≠`, `≤`, `<` | equals, differs, at most, less than | |
| `= true` / `= false` | "the model answers yes / no" | models compute yes/no answers; a theorem states which |
| `some x` / `none` | an answer / no answer | `approvals … = none`: no approval route exists |
| `[a, b]` | a list | `[.head, .minister]`: the Head, then the Minister |
| `[]` | the empty list | `coverage = []`: no faults found |
| `⟨…⟩`, `X.mk …` | a record, fields in order | `Contract.mk 400000000 false false false`: value, construction?, urgent?, funds? |
| `.head`, `.duty` | one value of a fixed list | the actor *Head*, the kind *duty* |
| `let x := …` | "where x is …" | names a value inside a statement |

### How the proofs work

Lean has a small, trusted core called the **kernel**. Every proof is reduced to steps the
kernel checks. The proofs in QPLean use a few methods:

| Proof | What it does | Used for |
|---|---|---|
| `by decide +kernel` | the kernel computes the statement out and checks that it comes out true | statements about fixed data: the 789 rules, a worked case, a list of faults |
| `by omega` | settles any statement made of `+`, `−`, `≤` and `<` on whole numbers | "20% of at most 250M is at most 50M" |
| `by simp [...]` | rewrites with the listed definitions until the goal is obvious | unfolding a model to see what it returns |
| `induction`, `cases` | proves a case at a time: for a list, the empty one, then one longer; for a yes/no fact, each value | "for every list of item bonds…" |
| a named theorem, such as `addWorkdays_le_span` | reuses a fact already proved | building general theorems from smaller ones |

`decide +kernel` works only when the statement can be computed out. Statements about all
contracts or all numbers cannot, so those use the other methods. That is why a worked case such
as `no_netting` has a one-line proof, while `minister_sticks` has a few lines of reasoning.

**Nothing is assumed.** Lean has an escape hatch, `sorry`, which means "trust me". QPLean uses
none. `lake env lean Axioms.lean` lists what each headline theorem depends on. Lean's standard
axioms may appear there, but `sorryAx` never does.

### What a proof guarantees, and what it does not

A proof guarantees that **the statement follows from the definitions**. It says nothing about
whether the definitions match the law. If an encoder misreads "less than" as "at most", Lean
will happily prove theorems about the misreading. Three things guard against that:

1. **Spans.** A rule must quote the Arabic it comes from. So a misreading is always shown next
   to the words it misreads.
2. **Second readings.** An independent reader judges every rule against the Arabic.
3. **Boundary theorems** (below). Their expected answers are read from the Arabic, not from
   the model, so the model has to agree with a separate reading.

## The kinds of theorems, from concrete to general

| Kind | What it says | Example | File |
|---|---|---|---|
| **Fact about the text** | the exact list of faults a check finds in levels 1–2 | `references = [21]`, `coverage = []` | `Gen/Checks.lean` |
| **Figure pin** | a model's number, unit and bound are the ones its rule states | `fig_reg_81_2_amounts` | `Semantics/Figures.lean` |
| **Worked case** | one fact pattern, one answer | `no_netting`, `Eval.caseB` | `Semantics/`, `Eval/Cases.lean` |
| **Boundary test** | a model just below, at and just above a threshold | `head_tender_waiver_500k` | `Semantics/Boundaries.lean` |
| **Sweep** | a model run on every fact pattern in a finite grid, with the exact list of exceptions | `bond_regions` | `Semantics/Sweeps.lean` |
| **General theorem** | holds for every contract, tender or award | `minister_sticks`, `bidder_specific_band` | `Semantics/` |
| **Best bound** | a figure that always works, and no smaller figure does | `least_cover`: 139 days | `Semantics/BondGap.lean` |
| **Property of the whole rule graph** | true of all 789 rules at once | `precedence_acyclic` | `Gen/Checks.lean` |
| **Guarantee about "unknown"** | when an answer is given with facts missing, it is right however those facts turn out | `bond_sound` | `Semantics/Partial.lean` |

One of each, in plain words:

**A fact about the text.** `references = [21]` says exactly one of the 67 cross-references fails
to resolve. It is the 22nd (lists count from 0): Reg Art. 22 says «الفقرتين السابقتين», "the two
preceding paragraphs", where the printed text has one. Because the theorem states the exact
list, a new fault breaks the build, and so does fixing this one. An empty list, as in
`coverage = []`, is a proof that there is no fault of that kind.

**A boundary test.** Reg 18 ¶3 lets the Head waive the tender bond for tenders «تقل عن» (less
than) QAR 500,000. So:

```lean
theorem head_tender_waiver_500k :
    headMayWaiveTender (plain 499999) = true ∧          -- QAR 499,999: yes
    headMayWaiveTender (plain 500000) = false ∧         -- QAR 500,000 exactly: no ("less than")
    headMayWaiveTender (plain 500000 .consultancy) = true ∧   -- consultancy: yes, at any value
    headMayWaiveTender (plain 500000 .warrantyMaintenance) = false ∧ …
```

Suppose a model compared with "at most" where the Arabic says "less than". This test would
catch it at QAR 500,000 exactly. The numbers are typed out on purpose: they are a check made
independently of the figure the model reads.

**A general theorem.** `bidder_specific_band` takes any ordinary tender from QAR 500,000 up to
QAR 1,000,000. For it, the Head can waive neither bond (his power stops below 500,000), yet a
national micro company owes neither (Reg 108 bis exempts it below 1M). So a tender clause
saying "bonds are required from all bidders" is always wrong in that band. One theorem covers
every tender value in the band, not a sample of them.

**A best bound.** `least_cover` has three parts, joined by `∧`:

```lean
theorem least_cover :
    (∀ a : Award, a.allowed = true → a.coveredBy 139 = true) ∧     -- 139 days always suffice,
    (∃ a : Award, a.allowed = true ∧ a.coveredBy 138 = false) ∧    -- 138 days sometimes don't,
    tenderBondValidity < 139                                        -- and the law's floor is 120.
```

In words: in every award the Regulation allows, a tender bond valid 139 days still covers the
day the performance bond falls due. There is at least one allowed award where 138 days do not.
The Regulation's minimum is 120. So the minimum leaves a gap of up to 19 days. This is a
finding for a lawyer to judge.

**A property of the whole graph.** `precedence_acyclic` says no rule is, through any chain of
"exception to", "subject to" and "notwithstanding" links, an exception to itself. It covers all
789 rules at once. The proof works by giving every rule a rank and checking that every link
goes down in rank.

**A guarantee about "unknown".** A model fed incomplete facts would quietly treat a missing
fact as "no". The front end in `Partial.lean` answers either `known a` or `unknown`, and an
`unknown` names the missing facts it turns on. `bond_sound` proves that a `known` answer is
right for every way the missing facts could turn out. So the system says "I don't know" rather
than guess.

## A second example: which exemptions reach a tender bond?

This example works at levels 2 to 4 together. The duty to lodge a tender bond is stated once in
the Law (Art. 13 ¶1) and once in the Regulation (Art. 18 ¶1). Five other provisions, in four
articles, carve exceptions out of it. When encoders write such a provision down, they add an
**edge** to the duty it limits, quoting the words that make it an exception. Nobody lists the
exceptions by hand. A query follows the edges:

```lean
#eval exceptionsTo "law-13.1"   -- ["law-7.4", "law-8bis.1", "law-14.1"]
#eval exceptionsTo "reg-18.1"   -- ["reg-18.4", "reg-108bis.1"]
```

(`#eval` runs something and prints the result; it proves nothing. A theorem,
`tender_bond_exceptions`, pins the same two lists, so an added or dropped exception breaks the
build.)

| Rule | Where | What it excepts |
|---|---|---|
| law-7.4 | Law 7 ¶2 | no bonds in a competition |
| law-8bis.1 | Law 8 bis | no tender bond in a practice or a direct agreement |
| law-14.1 | Law 14 | the Head may exempt SMEs, on a Qatar Development Bank undertaking |
| reg-18.4 | Reg 18 ¶3 | the Head may waive it before tendering: consultancy; technical, research, media, sponsorship and marketing services; tenders under QAR 500,000 |
| reg-108bis.1 | Reg 108 bis ¶1 | national micro companies, in tenders under QAR 1M |

The bonds model applies three of the five. Another theorem, `not_yet_modelled`, pins the two
it does not: law-8bis.1, which needs the tender method, and law-14.1. Read beside
reg-108bis.1, law-14.1 raises a drafting question. The Regulation exempts micro companies by its
text alone, where the Law asks for a Head's decision and a bank undertaking. The full example
is in [`examples/Exemptions.lean`](examples/Exemptions.lean).

## What it produces

| Output | |
|---|---|
| **The whole law as rules** | All 161 articles, as 789 rules: 394 duties, 174 powers, 92 definitions, 37 prohibitions, 26 penalties and others. Every sentence of the law is covered. |
| **Agreement between readers** | 91% of rules were judged right on first reading. After corrections, a fresh reader agreed with all 78 fixed rules. |
| **Findings** | Three errors in an earlier model, built from the rule pack rather than from the law (below). The tender-bond gap: 120 days can run out before the performance bond is due, which can be as late as day 139. |
| **Drafting questions** | [`docs/DRAFTING.md`](docs/DRAFTING.md): places where the Regulation may go beyond the Law, wrong cross-references, gaps (no deadline, no one named), typos, and English that says something different from the Arabic. |
| **Answer key** | Proved answers for an eval set of six synthetic tenders, used to test the MoF procurement auditor (`Eval/Cases.lean`). |
| **Benchmark** | [`bench/RESULTS.md`](bench/RESULTS.md): 43 pre-registered questions. Answered through the Lean models: 19 of the 30 in modelled areas right, none wrong, the rest "I don't know". Answered by reading the text directly: all right. QPLean's value is answers that cite their source and never guess, not more answers. |

Errors in the earlier model that this version caught:

- The Head **can** waive the performance bond (Reg 21 ¶5). The earlier model proved it could not.
- A contract cut of more than 20% is decided by the **Government Body**, not the Head (Reg 81 ¶3).
- Increases and decreases are **never netted** (Reg 81 ¶5): the `no_netting` example above.

The earlier model "proved" false things because its definitions were wrong, not its proofs.
That is the limit described in
[What a proof guarantees](#what-a-proof-guarantees-and-what-it-does-not), and the reason this
version starts from the text.

## Potential uses

- **Auditing tenders before publication.** Check a tender's bonds, periods and approvals against
  the rules, with each finding citing the article and paragraph.
- **Answer keys for AI.** Give the procurement auditor proved answers to test against. This is
  already done for one eval set.
- **Legal and drafting review.** Give MoF's lawyers a list of conflicts between the Law and the
  Regulation, gaps and wrong cross-references, each tied to the text.
- **Testing amendments.** Change a figure or a rule, such as the 2024 amendments to the Law, and
  see every rule and model it affects.
- **Answering questions with citations.** "Who approves a 25% increase on a construction
  contract?" gets an answer built from the rules, quoting the Arabic.
- **Checking the English.** Find where the official English says something different from the
  Arabic (Reg 81 ¶1.4 is one: the English counts decreases too).

## Limits

- **No lawyer has reviewed it.** AI readers read the rules, and the second reading measures
  agreement between them, not correctness. The findings and drafting questions are questions
  for a lawyer.
- **Lean proves the rules match the text, not that they read it rightly.** It proves every rule
  quotes the law and no sentence is skipped. Whether a sentence is understood correctly is the
  readers' job.
- **The models cover part of the law.** Bonds, deadlines, fines and contract changes are
  modelled. The rest is encoded as rules (level 2) but has no model (level 3) yet.

## Repository layout

```
sources/     the four official PDFs (Law 24 of 2015, Regulation 16 of 2019; Arabic and English)
pipeline/    Python: PDFs → law/text.json, norm checks, Lean generation
law/         text.json (the provision tree), norms/*.json (the rules), reviews/*.json
QPLean/      the Lean library: Core/ and Semantics/ by hand, Gen/ generated
examples/    worked cases, run with `lake env lean`; not part of the library build
bench/       the pre-registered benchmark: questions, key, both arms' answers, results
docs/        TECHNICAL, PLAN, DRAFTING (questions for a lawyer), ENCODING (how to write rules)
```

The Lake project is the repository root: run `lake build` from here. The files in `bench/`
were written before the project had its own repository and are kept as they were, so they
name the old paths `lean/` (now `QPLean/` and `examples/`), `law/DRAFTING.md`, `TECHNICAL.md`
and `PLAN.md` (now in `docs/`).

## More

- [`docs/PLAN.md`](docs/PLAN.md): the current plan, with status.
- [`docs/TECHNICAL.md`](docs/TECHNICAL.md): the pipeline, every check and its result, the second-reading
  rounds, the models and the open schema gaps.
- [`docs/DRAFTING.md`](docs/DRAFTING.md): the drafting questions for a lawyer.
- [`docs/ENCODING.md`](docs/ENCODING.md): how to write and review rules.
- [`examples/TwoCases.lean`](examples/TwoCases.lean): two worked cases to run and edit
  (a contract change that needs the Minister; the tender-bond gap, with real dates).
- [`examples/Exemptions.lean`](examples/Exemptions.lean): the bond exemptions
  collected from the rule graph and applied to a tender.
- [`examples/Unknown.lean`](examples/Unknown.lean): answers that say "unknown" when a
  fact is missing.

The best way to learn to read the theorems is to change one and watch it fail. Open
`examples/TwoCases.lean` and change a number, then run it.

```sh
python3 pipeline/show.py reg-81           # level 1: an article as the pipeline cut it
python3 pipeline/check_norms.py           # level 2: check the rule files against the text (seconds)
python3 pipeline/gen_lean.py              # levels 1–2 → Lean
lake build                                # Lean proves everything (about 3 minutes)
lake env lean Axioms.lean                 # what each headline theorem rests on: no sorryAx
lake env lean examples/TwoCases.lean      # two worked cases (a second)
lake env lean examples/Exemptions.lean    # the bond exemptions, from the rule graph
lake env lean examples/Unknown.lean       # answers that say "unknown"
```
