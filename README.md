# QPLean: Qatar's procurement law, as code a computer can check

QPLean turns Qatar's procurement law into precise, machine-checked rules. It covers Law No. 24
of 2015 on Tenders and Auctions and its Executive Regulation. Every obligation, permission,
deadline and threshold in the law is written down as a rule. Each rule is tied word for word to
the official Arabic text, and a proof checker (Lean 4) verifies the whole set.

The result is a version of the law you can compute with. You can ask who must approve a change,
by when, and above what amount. The answer points back to the exact words of the law, and a
mistake in the rules stops the build.

## How it works

```mermaid
flowchart LR
    A["<b>1. The law</b><br/>official PDFs<br/>Arabic and English"]
    B["<b>2. Structured text</b><br/>161 articles<br/>split into paragraphs and items"]
    C["<b>3. Rules</b><br/>each command written down:<br/>who, must or may, when, how much"]
    D["<b>4. Second reading</b><br/>an independent reader<br/>checks every rule"]
    E["<b>5. Proof</b><br/>Lean checks every rule<br/>against the text"]
    F["<b>Outputs</b><br/>789 rules · findings<br/>drafting questions"]
    G["<b>Uses</b><br/>audit tenders · answer AI evals<br/>review drafts · test amendments"]

    A --> B --> C --> D --> E --> F --> G
    D -. "corrections" .-> C
```

1. **The law.** We start from the official PDFs. The Arabic is the law; the English is a
   translation and is used only as a guide.
2. **Structured text.** A script breaks each article into its paragraphs and numbered items, so
   every sentence has an address, such as "Regulation Art. 81, paragraph 1, item 4".
3. **Rules.** Each command in the text becomes one rule: who it binds (the Head, the Committee,
   the bidder), whether they must, may or must not act, on what conditions, within what time, up
   to what amount, and how it relates to other rules. Every rule quotes the Arabic it comes from.
4. **Second reading.** A different reader re-reads the article in Arabic and judges each rule.
   Disagreements are fixed, then a fresh reader checks the fixes.
5. **Proof.** Lean checks that every quote is really in the text and every sentence of the law
   is covered by some rule. It also checks that every "must", "may" and "except" is accounted
   for, and that no chain of exceptions loops back on itself. It then proves the theorems about
   how the rules combine.

## What it produces

| Output | |
|---|---|
| **The whole law as rules** | All 161 articles, as 789 rules: 394 duties, 174 powers, 92 definitions, 37 prohibitions, 26 penalties and others. Every sentence of the law is covered. |
| **Agreement between readers** | 91% of rules were judged right on first reading. After corrections, a fresh reader agreed with all 78 fixed rules. |
| **Findings** | Three errors in an earlier model, which had been built from the rule pack rather than from the law (below). A gap in the bond rules: a tender bond valid for the minimum 120 days can expire before the performance bond falls due (as late as day 139). |
| **Drafting questions** | [`law/DRAFTING.md`](law/DRAFTING.md): places where the Regulation may go beyond the Law, wrong cross-references, gaps (no deadline, no one named), typos, and English that says something different from the Arabic. |
| **Answer key** | Proved answers for an eval set of six synthetic tenders, used to test the MoF procurement auditor. |

Errors in the earlier model that this version caught:

- The Head **can** waive the performance bond (Reg 21 ¶5). The earlier model proved it could not.
- A contract cut of more than 20% is decided by the **Government Body**, not the Head (Reg 81 ¶3).
- Increases and decreases to a contract are **never netted** (Reg 81 ¶5): the example below.

## A real example: when does a contract change need the Minister?

**Step 1: the law.** Regulation Art. 81 ¶1 lets the Head change a contract by up to 20%. Above
QAR 50 million, it adds:

> فإذا تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) خمسين مليون ريال وجب الحصول على موافقة الوزير
>
> *If the total upward adjustment exceeds QAR 50,000,000, the Minister's approval must be obtained.*

and ¶5 says how to count:

> ولا يجوز حساب نسبة صافي الأوامر التغييرية أو خصم التعديلات التي تمت بالتخفيض من التي تمت بالزيادة
>
> *The net of the change orders may not be computed, nor decreases deducted from increases.*

**Step 2: the rule, as an encoder writes it down** (`law/norms/reg-081.json`, shortened):

```json
{
  "id": "reg-81.2",
  "kind": "duty",
  "actor": "head",
  "statement": "If the total upward adjustment exceeds QAR 50,000,000, the Minister's approval must be obtained.",
  "quote": "وجب الحصول على موافقة الوزير",
  "steps": [{"kind": "approval", "by": "minister", "quote": "موافقة الوزير"}],
  "amounts": [{"value": 50000000, "unit": "qar", "bound": "moreThan",
               "of": "the total upward adjustment of the contract",
               "quote": "تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) خمسين مليون ريال"}]
}
```

**Step 3: the same rule in Lean**, generated from the file. Quotes become word positions in the
law, so a rule cannot quote words the law doesn't contain (`Gen/Norms.lean`, shortened):

```lean
def n_reg_81_2 : Norm :=
  { id := "reg-81.2", kind := .duty, actor := .head,
    steps := [{ kind := .approval, by_ := .minister, span := ⟨463, 52, 2⟩ }],  -- «موافقة الوزير»
    amounts := [{ value := 50000000, unit := .qar, bound := .moreThan,
                  span := ⟨463, 40, 9⟩ }],  -- «تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) …»
    … }
```

The models never type the number 50,000,000 themselves. They read it from this rule, and a
theorem pins it, so a change to the rule shows up wherever the figure is used:

```lean
def ministerAbove : Nat := amountOf n_reg_81_2
theorem ministerAbove_eq : ministerAbove = 50000000 := by decide +kernel
```

**Step 4: a theorem about how the rules combine.** Take a QAR 400M contract changed three times:
+30M, then −10M, then +25M. Netted, the change is 45M, under the threshold. Counted the way ¶5
requires, increases alone come to 55M. So the third order needs the Minister:

```lean
theorem no_netting :
    let k : Contract := ⟨400000000, false, false, false⟩
    let hs := [ChangeOrder.mk 30000000 true, ⟨10000000, false⟩]   -- +30M, then −10M
    let c := ChangeOrder.mk 25000000 true                          -- then +25M
    30000000 + 25000000 - 10000000 ≤ ministerAbove ∧               -- the net is under 50M…
    approvals k hs c = some [.head, .minister] := by               -- …yet the Minister must approve
  decide +kernel
```

Lean checks this proof itself. A related theorem, `minister_sticks`, proves the general case:
once a contract's increases pass QAR 50M, every later increase needs the Minister, whatever the
decreases.

## A second example: which exemptions reach a tender bond?

**The question.** A government body tenders a QAR 750,000 supply contract. Must every bidder lodge
a tender bond, and the winner a performance bond?

**Step 1: the rule and its exceptions sit in different places.** The duty is stated twice, in
the Law (Art. 13 ¶1, «يجب أن يُقدم مع كل عطاء تأمين مؤقت») and in the Regulation (Art. 18 ¶1,
«يقدم مع كل عطاء تأمين مؤقت»). Five other provisions, in four articles across the two
instruments, carve exceptions out of it. When encoders write down such a provision, they add an
edge to the duty it limits, quoting the words that make it an exception
(`law/norms/reg-108bis.json`, shortened):

```json
{
  "id": "reg-108bis.1",
  "kind": "exemption",
  "statement": "In tenders worth less than QAR 1,000,000, national micro-sized companies are exempt from lodging the tender bond and the performance bond.",
  "amounts": [{"value": 1000000, "unit": "qar", "bound": "lessThan", "quote": "تقل قيمتها عن مليون ريال"}],
  "edges": [{"kind": "exception", "target": "reg-18.1", "quote": "من تقديم التأمين المؤقت والنهائي"},
            {"kind": "exception", "target": "reg-21.2", "quote": "من تقديم التأمين المؤقت والنهائي"}]
}
```

**Step 2: Lean collects the exceptions from the graph.** Nobody lists them by hand. A query
follows every exception edge that points at either duty:

```lean
#eval exceptionsTo "law-13.1"   -- ["law-7.4", "law-8bis.1", "law-14.1"]
#eval exceptionsTo "reg-18.1"   -- ["reg-18.4", "reg-108bis.1"]
```

| Rule | Where | What it excepts | The Arabic the edge quotes |
|---|---|---|---|
| law-7.4 | Law 7 ¶2 | no bonds in a competition | «ولا تسري على المسابقة الأحكام المتعلقة بالتأمين المؤقت والنهائي» |
| law-8bis.1 | Law 8 bis | no tender bond in a practice or a direct agreement | «لا تسري على الممارسة والاتفاق المباشر الأحكام المتعلقة بالتأمين المؤقت» |
| law-14.1 | Law 14 | the Head may exempt SMEs, on a Qatar Development Bank undertaking | «من تقديم التأمين المؤقت والنهائي» |
| reg-18.4 | Reg 18 ¶3 | the Head may waive it before tendering: consultancy; technical, research, media, sponsorship and marketing services; tenders under QAR 500,000 | «الإعفاء قبل الطرح من تقديم التأمين المؤقت» |
| reg-108bis.1 | Reg 108 bis ¶1 | national micro companies are exempt in tenders under QAR 1M | «من تقديم التأمين المؤقت والنهائي» |

A theorem pins the list, so if an encoder adds, drops or retargets an exception, the example
stops compiling:

```lean
theorem tender_bond_exceptions :
    exceptionsTo "law-13.1" = ["law-7.4", "law-8bis.1", "law-14.1"] ∧
    exceptionsTo "reg-18.1" = ["reg-18.4", "reg-108bis.1"] := by decide +kernel
```

**Step 3: apply them to the tender.** The bonds model (`Semantics/Bonds.lean`) runs the tender
for two bidders:

```text
Head may waive the tender bond (reg-18.4)?      false
Head may waive the performance bond (reg-21.6)? false
ordinary bidder owes  tender bond true  · performance bond true
micro company owes    tender bond false · performance bond false
```

Neither of the Head's waivers applies, because the tender is for supply and is over QAR 500,000.
Yet a national micro company owes neither bond, because the tender is under QAR 1M. So a flat
"bonds required from all bidders" clause is wrong for this tender, and the Head cannot make it
right with a waiver. `bidder_specific_band` proves this for every ordinary tender from QAR 500,000
to 1M. If the subject is changed to warranty and maintenance, the answers split: the Head may waive
the performance bond (Reg 21 ¶5) but still not the tender bond (Reg 18 ¶3).

**Step 4: the graph checks the model.** The bonds model applies three of the five exceptions.
The graph names the other two, and a theorem pins them:

```lean
theorem not_yet_modelled :
    (exceptionsTo "law-13.1" ++ exceptionsTo "reg-18.1").filter (!modelled.contains ·) =
      ["law-8bis.1", "law-14.1"] := by decide +kernel
```

law-8bis.1 depends on the tender method, which the model does not record yet. law-14.1 is the
Law's own SME route, a Head's decision on a Qatar Development Bank undertaking. Read beside
reg-108bis.1, it raises one of the drafting questions in [`law/DRAFTING.md`](law/DRAFTING.md):
the Regulation exempts micro companies by its text alone, where the Law asks for a decision and
an undertaking.

The whole example is in [`lean/examples/Exemptions.lean`](lean/examples/Exemptions.lean). To run
it from `lean/`: `lake env lean examples/Exemptions.lean`.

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

- **No lawyer has reviewed it.** The rules were read by AI readers, and the second reading
  measures agreement between them, not correctness. The findings and drafting questions are
  questions for a lawyer.
- **Lean proves the rules match the text, not that they read it rightly.** It proves every rule
  quotes the law and no sentence is skipped. Whether a sentence is understood correctly is the
  readers' job.
- **The models cover part of the law.** Bonds, fines and contract changes are modelled so far. The
  rest is encoded as rules but not yet modelled.

## More

- [`TECHNICAL.md`](TECHNICAL.md): the pipeline, every check and its result, the second-reading
  rounds, the models and the open schema gaps.
- [`law/DRAFTING.md`](law/DRAFTING.md): the drafting questions for a lawyer.
- [`law/norms/ENCODING.md`](law/norms/ENCODING.md): how to write and review rules.
- [`lean/examples/TwoCases.lean`](lean/examples/TwoCases.lean): two worked cases to run and edit
  (a contract variation that needs the Minister; the tender-bond gap, with real dates).
- [`lean/examples/Exemptions.lean`](lean/examples/Exemptions.lean): the bond exemptions collected
  from the rule graph and applied to a tender (the second example above).

```sh
python3 pipeline/check_norms.py      # check the rule files against the text (seconds)
python3 pipeline/gen_lean.py         # generate the Lean
cd lean && lake build                # Lean proves everything (about 3 minutes)
lake env lean examples/TwoCases.lean # run the two worked cases (a second)
lake env lean examples/Exemptions.lean # the bond exemptions, from the graph
```
