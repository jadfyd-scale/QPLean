import QPLean

/-!
# Five benchmark questions, answered from the norms' typed fields

Run from the repo root after `lake build`:

    lake env lean examples/Queries.lean

Arm A of the benchmark (`bench/RESULTS.md`) abstained on q05, q23, q27, q28 and q29: no model
read the approval steps or the removal period, though the norms record them. Here the query layer
(`QPLean/Semantics/Query.lean`) reads them. This is **post hoc**, after the key was seen; it is
not part of the pre-registered run (see `bench/QUERY_LAYER.md`).

How each question is answered:
* **The reader picks the norm** that governs the case, by id, from its statement (as a lawyer
  picks the article). Conditions are quoted text, so the layer cannot pick it.
* **The layer reads the norm**: its chain of acts (steps, then the actor's own power), its periods
  and amounts, each answer cited by norm id and span.
* **An option is required** when some act in the governing norms' chains meets it. An option the
  chains do not contain is not required by those norms.
-/

open QP QP.Gen QP.Query QP.Semantics
open QP.Semantics.Partial (Answer Fact)

/-- The governing norms, looked up by id. -/
def govern (ids : List String) : List Norm := ids.filterMap (byId norms ·)

/-- The option letters the governing norms require. -/
def letters (ns : List Norm) (opts : List (String × Need)) : List String :=
  opts.filterMap fun (l, q) => if (requiresAny ns q).val? == some true then some l else none

/-! ## q05 · Waiving the tender bond for a consultancy tender

(a) approval of the Head; (b) a reasoned recommendation of the Competent Department; (c) approval
of the Committee; (d) approval of the Minister; (e) a pledge from Qatar Development Bank.

Governing norm: reg-18.4 (Reg 18 ¶3: the Head may waive the tender bond before tendering; item 1,
consultancy tenders, is one of its `any` conditions). -/

def q05opts : List (String × Need) :=
  [("a", .authorises .head), ("b", .step .recommendation .competentDept (reasoned := true)),
   ("c", .authorises .committee), ("d", .authorises .minister),
   ("e", .authorises (.other "Qatar Development Bank"))]

#eval chain n_reg_18_4 |>.map (·.val)
  -- recommendation by competentDept (reasoned), approval by head, head holds the power
#eval approvers n_reg_18_4 |>.map fun c => (c.val, c.cite.norm)
#eval requires n_reg_18_4 (.step .recommendation .competentDept (reasoned := true))
  -- found true, cited at «بناءً على توصية مسببة من الإدارة المختصة»
#eval letters (govern ["reg-18.4"]) q05opts   -- ["a", "b"]; key: ["a", "b"]

theorem q05 : letters (govern ["reg-18.4"]) q05opts = ["a", "b"] := by decide +kernel

/-! ## q23 · Increasing quantities by 5% during the warranty period (QAR 6M contract)

(a) a decision of the Head; (b) a reasoned recommendation of the Committee; (c) the contractor's
consent; (d) the Minister's approval; (e) that the case be urgent or an emergency.

Governing norms: reg-81.3 (Reg 81 ¶1.3, the exception for the maintenance or warranty period),
always; reg-81.2 (the Minister, above QAR 50M of total increases) and reg-81.4 (urgent
construction increases above 20%), each only if its amount is met. Their amounts are tested
against the case's figures, read as `Answer`s, so a figure the question leaves out is named. -/

structure Q23 where
  contractValue : Option Nat
  earlierIncreases : Option Nat
  orderAmount : Option Nat

/-- reg-81.9: increases are totalled on their own, over the contract's change orders. -/
def Q23.upTotal (q : Q23) : Answer Nat :=
  plus (stated .earlierIncreases q.earlierIncreases) (stated .orderAmount q.orderAmount)

/-- Does reg-81.2's QAR 50M (total increases, moreThan) bite? -/
def Q23.minister (q : Q23) : Answer (Read Bool) := meets n_reg_81_2 0 q.upTotal

/-- Does reg-81.4's 20% (of the contract value, moreThan) bite? -/
def Q23.overBand (q : Q23) : Answer (Read Bool) :=
  meets n_reg_81_4 0 q.upTotal (stated .contractValue q.contractValue)

def q23opts : List (String × Need) :=
  [("a", .authorises .head), ("b", .step .recommendation .committee (reasoned := true)),
   ("c", .step .consent .contractor), ("d", .authorises .minister)]

/-- The letters required, or the facts the answer waits for. `none` would mean a norm did not
    record the amount tested (it never happens here: see `q23`). (e), urgency, is a condition of
    reg-81.4 only («في الحالات العاجلة أو الطارئة»), so it is required exactly when reg-81.4
    governs. -/
def Q23.answer (q : Q23) : Answer (Option (List String)) :=
  match q.minister, q.overBand with
  | .known (.found m _), .known (.found o _) =>
    let ns := [n_reg_81_3] ++ (if m then [n_reg_81_2] else []) ++ (if o then [n_reg_81_4] else [])
    .known (some (letters ns q23opts ++ (if o then ["e"] else [])))
  | .known _, .known _ => .known none
  | a, b => .unknown (a.missing ++ b.missing).eraseDups

/-- The question: a QAR 6M contract, a +5% (QAR 300,000) increase, read as the first change. -/
def q23case : Q23 := ⟨some 6000000, some 0, some 300000⟩

#eval chain n_reg_81_3 |>.map (·.val)
  -- recommendation by committee (reasoned), consent by contractor, head holds the power
#eval q23case.minister    -- known (found false, cited at reg-81.2's QAR 50M)
#eval q23case.overBand    -- known (found false, cited at reg-81.4's 20%)
#eval q23case.answer      -- known (some ["a", "b", "c"]); key: ["a", "b", "c"]
-- The question does not say there were no earlier increases. Left open, the answer waits for it:
#eval ({ q23case with earlierIncreases := none } : Q23).answer
  -- unknown [earlierIncreases]

theorem q23 : q23case.answer = .known (some ["a", "b", "c"]) := by decide +kernel

theorem q23_open :
    ({ q23case with earlierIncreases := none } : Q23).answer =
      .unknown [.earlierIncreases] := by decide +kernel

/-! ## q27 · Exempting the contractor from the delay fine because the delay caused no damage

(a) a decision of the Head; (b) a reasoned recommendation of the Committee; (c) the opinion of the
Competent Department; (d) the Minister's approval; (e) proof that the delay was due to reasons
beyond the contractor's control.

Governing norm: law-21.5 (Law 21 ¶3, the no-damage ground). (e) is not an act but the condition of
a different norm, law-21.4 (Law 21 ¶2, causes beyond the contractor's control); law-21.5 has one
condition of its own, the absence of damage. -/

def q27opts : List (String × Need) :=
  [("a", .authorises .head), ("b", .step .recommendation .committee (reasoned := true)),
   ("c", .step .consultation .competentDept), ("d", .authorises .minister)]

#eval chain n_law_21_5 |>.map (·.val)
  -- consultation of competentDept, recommendation by committee (reasoned), decision by head, …
#eval conditionsOf n_law_21_5   -- found (1, all), cited at «إذا لم ينتج عن التأخير ضرر.»
#eval conditionsOf n_law_21_4   -- found (1, all), cited at «إذا ثبت أن التأخير لأسباب خارجة عن إرادته.»
#eval letters (govern ["law-21.5"]) q27opts   -- ["a", "b", "c"]; key: ["a", "b", "c"]

theorem q27 :
    letters (govern ["law-21.5"]) q27opts = ["a", "b", "c"] ∧
    (conditionsOf n_law_21_5).val? = some (1, .all) := by decide +kernel

/-! ## q28 · Rejected items worth QAR 400,000, removed on day 50

reg-78.1 gives the removal period (15 days, at most, from notification of the rejection). The
storage charge itself is the existing model, `Fines.storageCharge` (reg-78.2: 1% a day, at most
30 days). Arm A had the charge but not the period. -/

#eval period n_reg_78_1               -- found {n := 15, unit := days, bound := atMost, from_ := …}
#eval ask norms "reg-78.1" (lateBy · 0 { days := some 50 })   -- found 35
#eval (lateBy n_reg_78_1 0 { days := some 50 }).val?.map (storageCharge 400000)
  -- some 120000; key: 120000

theorem q28 : (lateBy n_reg_78_1 0 { days := some 50 }).val?.map (storageCharge 400000) =
    some 120000 := by decide +kernel

/-! ## q29 · Items worth QAR 200,000, removed on day 20, of which 14 were working days

The trap: the period is in days, not working days. `lateBy` counts in the period's own unit, so
the 14 working days are not read. -/

#eval (period n_reg_78_1).val?.map (·.unit)     -- some days
#eval lateBy n_reg_78_1 0 { days := some 20, workingDays := some 14 }   -- found 5
#eval (lateBy n_reg_78_1 0 { days := some 20, workingDays := some 14 }).val?.map (storageCharge 200000)
  -- some 10000; key: 10000
-- Given only the working days, the answer names what it needs instead of guessing:
#eval lateBy n_reg_78_1 0 { workingDays := some 14 }
  -- needs ["days elapsed since the date the contractor is notified of the rejection"]

theorem q29 :
    (period n_reg_78_1).val?.map (·.unit) = some .days ∧
    (lateBy n_reg_78_1 0 { days := some 20, workingDays := some 14 }).val?.map
      (storageCharge 200000) = some 10000 ∧
    (lateBy n_reg_78_1 0 { workingDays := some 14 }).val? = none := by decide +kernel

/-! ## What the layer says when the norm does not record it -/

#eval startOf n_reg_17_4      -- not recorded: the text names no start (see `period_starts`)
#eval period n_law_21_2       -- not recorded: a time with no figure (the additional period)
#eval amount n_law_21_7       -- not recorded: a sum with no figure (full compensation)
#eval lateBy n_reg_19_2 0 { days := some 130 }   -- not recorded: 120 days is a minimum, not a limit
#eval ask norms "reg-999.1" actorOf               -- not recorded: no norm has this id
