# Supplementary: five abstentions answered through the query layer (post hoc)

**Post hoc. Not part of the pre-registered run.** Written 9 Dec 2026, after `RESULTS.md`, by an
agent that had read `key.jsonl`. `RESULTS.md`, `answers_A.jsonl`, the key and the hashes in
`PREREGISTRATION.md` are unchanged; the scores there stand (arm A 19/30 on modelled items). This
note only checks PLAN #9's claim that five of arm A's eleven modelled abstentions need nothing but
a way to read what the norms already record.

The query layer is `QPLean/Semantics/Query.lean`; the answers are `examples/Queries.lean`
(`lake env lean examples/Queries.lean`), each pinned by a theorem proved by `decide +kernel`.

How each answer is made:

1. **The norm is picked by the reader**, by id, from its statement. The layer cannot pick it:
   conditions such as "during the warranty period" or "the delay caused no damage" are quoted
   text, not predicates.
2. **The layer reads that norm's typed fields**: its chain of acts (steps, then the actor's own
   power), its periods and its amounts. Every value carries the norm id and the span it rests on.
3. **An option is "required"** when an act in the governing norms' chains meets it; an option the
   chains do not contain is not required by those norms.

| Item | Query | Answer, with citation | Key | |
|---|---|---|---|---|
| q05 | `letters (govern ["reg-18.4"]) q05opts`: chain of reg-18.4 = reasoned recommendation of the Competent Department, approval of the Head, the Head's power | **a, b**. reg-18.4 (Reg 18 ¶3), recommendation at «بناءً على توصية مسببة من الإدارة المختصة», approval at «بموافقة الرئيس» | a, b | match |
| q23 | `q23case.answer`: chain of reg-81.3; plus reg-81.2 if its QAR 50M (moreThan, total increases) is met; plus reg-81.4 (and so urgency) if its 20% (moreThan, of contract value) is met. Facts: value 6,000,000, order 300,000, earlier increases 0 | **a, b, c**. reg-81.3 (Reg 81 ¶1.3): reasoned Committee recommendation, contractor's consent, the Head's power. reg-81.2: 300,000 is not > 50,000,000 (`found false`, at its amount span). reg-81.4: 5% is not > 20% (`found false`), so neither the Minister nor urgency | a, b, c | match |
| q27 | `letters (govern ["law-21.5"]) q27opts` and `conditionsOf n_law_21_5` | **a, b, c**. law-21.5 (Law 21 ¶3): consultation of the Competent Department, reasoned Committee recommendation, decision of the Head. Its one condition is «إذا لم ينتج عن التأخير ضرر»; (e) is the condition of law-21.4 (Law 21 ¶2), a different norm | a, b, c | match |
| q28 | `lateBy n_reg_78_1 0 {days := 50}`, then the existing `Fines.storageCharge 400000` | **120,000**. reg-78.1 (Reg 78 ¶1): 15 days at most from notification, so 35 days late; reg-78.2 (via `Figures`): 1% a day for at most 30 days, 30% of 400,000 | 120,000 | match |
| q29 | `lateBy n_reg_78_1 0 {days := 20, workingDays := 14}`, then `storageCharge 200000` | **10,000**. reg-78.1's unit is `days`, so the 14 working days are not read: 5 days late, 5% of 200,000 | 10,000 | match |

**5 of 5 match the key.** Had these answers been in arm A's run, A would have scored 24/30 on
modelled items (80%), still below B's 30/30. That is a counterfactual, not a score: the questions,
the norm choices and the option mapping were all seen with the key available.

Caveats a reader should weigh:

- **The norm choice is the reader's.** For q23 and q27 it carries part of the answer: that the
  warranty-period exception (reg-81.3) governs, and that (e) belongs to law-21.4, not law-21.5.
- **q23 assumes no earlier increases.** The question does not say so (the key and arm A read it
  the same way). Left open, the layer answers `unknown [earlierIncreases]`
  (`q23_open`), as the shared assumptions require.
- **Option mapping.** "Decision of the Head" is met by an approval or decision step of the Head or
  by the Head holding the power (reg-81.3 records the Head as actor, with no separate decision
  step). "Opinion of" is a `consultation` step. "A pledge from QDB" is met by no act in the chain.
- **q28 and q29 still use a model** (`Fines.storageCharge`) for the charge; the query layer
  supplies the delay it lacked.
