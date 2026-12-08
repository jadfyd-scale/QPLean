import QPLean.Gen.Norms

/-!
# QPLean.Semantics.Figures: every figure a model uses, read from the law

The models in `Semantics/` compute with periods, percentages and thresholds. None of them
writes a number. Each figure is defined here by reading it from the encoded norm that states
it, and a `fig_` theorem pins the figure's value, unit and bound together. So:

* a model can only use a figure some norm states;
* if a norm file changes a figure, its unit (days against working days) or its bound
  (at most against less than), its `fig_` theorem stops compiling and names the norm;
* each `_eq` lemma turns a figure into a literal for `omega` and `decide`.

The norms themselves are generated from `law/norms/*.json`, and each period and amount
carries a span into the Arabic text (see `Gen/Norms.lean`, where every quote is printed).
-/

namespace QP

/-- A period's figure: number, unit and bound. -/
def Period.fig (p : Period) : Nat × TimeUnit × Bound := (p.n, p.unit, p.bound)

/-- An amount's figure: value, unit and bound. -/
def Amount.fig (a : Amount) : Nat × AmountUnit × Bound := (a.value, a.unit, a.bound)

namespace Semantics
open QP.Gen

/-- The `i`-th period a norm states (0 when there is none, which the `fig_` theorems rule out). -/
def periodOf (n : Norm) (i : Nat := 0) : Nat := ((n.periods.drop i).head?.map (·.n)).getD 0

/-- The `i`-th amount a norm states. -/
def amountOf (n : Norm) (i : Nat := 0) : Nat := ((n.amounts.drop i).head?.map (·.value)).getD 0

/-! ## Bonds and bid validity (Reg. Arts. 18, 19, 21, 22, 26) -/

/-- reg-18.2: the tender bond is at most this percentage of the estimated value. -/
def tenderBondPct : Nat := amountOf n_reg_18_2
/-- reg-18.5: per item, the same cap on each item's estimated value. -/
def tenderBondItemPct : Nat := amountOf n_reg_18_5
/-- reg-18.4 (¶3.3): the Head may waive the tender bond below this tender value. -/
def headTenderWaiverBelow : Nat := amountOf n_reg_18_4
/-- reg-19.2: the tender bond is valid at least this many days from the bid deadline. -/
def tenderBondValidity : Nat := periodOf n_reg_19_2
/-- reg-21.1: the performance bond is at least this percentage of the contract value. -/
def perfBondPct : Nat := amountOf n_reg_21_1
/-- reg-21.6 (¶5.3): the Head may waive the performance bond below this operation value. -/
def headPerfWaiverBelow : Nat := amountOf n_reg_21_6
/-- reg-22.1: working days to lodge the performance bond after notice of award. -/
def perfBondDays : Nat := periodOf n_reg_22_1
/-- reg-22.3: the same, for a contractor from outside the State. -/
def perfBondDaysForeign : Nat := periodOf n_reg_22_3
/-- reg-22.4: working days either period may be extended by, at most. -/
def perfBondExtMax : Nat := periodOf n_reg_22_4
/-- reg-26.1: days bids are valid from the end of the submission period. -/
def bidValidity : Nat := periodOf n_reg_26_1
/-- reg-26.3: working days the Committee may extend bid validity by, at most. -/
def bidValidityExtMax : Nat := periodOf n_reg_26_3
/-- reg-108bis.1: below this tender value, national micro companies owe neither bond. -/
def microBondCap : Nat := amountOf n_reg_108bis_1

/-! ## Rejected items and delay (Reg. Arts. 78, 80) -/

/-- reg-78.2: storage charge, percent of the items' value per day of delay. -/
def storagePctPerDay : Nat := amountOf n_reg_78_2
/-- reg-78.2: storage is charged for at most this many days. -/
def storageMaxDays : Nat := periodOf n_reg_78_2
/-- reg-80.3 (¶1.1): delay fines are capped at this percentage of the whole contract. -/
def delayCapPct : Nat := amountOf n_reg_80_3
/-- reg-80.4 (¶1.2): or of the late part only, where the parts are not linked. -/
def partialDelayCapPct : Nat := amountOf n_reg_80_4

/-! ## Varying a contract (Reg. Art. 81) -/

/-- reg-81.1: the Head may vary a contract by at most this percentage. -/
def variationBandPct : Nat := amountOf n_reg_81_1
/-- reg-81.2: total upward adjustment above this needs the Minister. -/
def ministerAbove : Nat := amountOf n_reg_81_2

/-! ## Every figure, pinned to its norm: value, unit and bound, as the norm states them -/

theorem fig_reg_18_2_amounts : n_reg_18_2.amounts.map Amount.fig = [(5, .percent, .atMost)] := by decide +kernel
theorem fig_reg_18_5_amounts : n_reg_18_5.amounts.map Amount.fig = [(5, .percent, .atMost)] := by decide +kernel
theorem fig_reg_18_4_amounts : n_reg_18_4.amounts.map Amount.fig = [(500000, .qar, .lessThan)] := by decide +kernel
theorem fig_reg_19_2_periods : n_reg_19_2.periods.map Period.fig = [(120, .days, .atLeast)] := by decide +kernel
theorem fig_reg_21_1_amounts : n_reg_21_1.amounts.map Amount.fig = [(10, .percent, .atLeast)] := by decide +kernel
theorem fig_reg_21_6_amounts : n_reg_21_6.amounts.map Amount.fig = [(500000, .qar, .lessThan)] := by decide +kernel
theorem fig_reg_22_1_periods : n_reg_22_1.periods.map Period.fig = [(15, .workingDays, .within)] := by decide +kernel
theorem fig_reg_22_3_periods : n_reg_22_3.periods.map Period.fig = [(20, .workingDays, .within)] := by decide +kernel
theorem fig_reg_22_4_periods : n_reg_22_4.periods.map Period.fig = [(5, .workingDays, .atMost)] := by decide +kernel
theorem fig_reg_26_1_periods : n_reg_26_1.periods.map Period.fig = [(90, .days, .exactly)] := by decide +kernel
theorem fig_reg_26_3_periods : n_reg_26_3.periods.map Period.fig = [(10, .workingDays, .atMost)] := by decide +kernel
theorem fig_reg_108bis_1_amounts : n_reg_108bis_1.amounts.map Amount.fig = [(1000000, .qar, .lessThan)] := by decide +kernel
theorem fig_reg_78_2_amounts : n_reg_78_2.amounts.map Amount.fig = [(1, .percent, .exactly)] := by decide +kernel
theorem fig_reg_78_2_periods : n_reg_78_2.periods.map Period.fig = [(30, .days, .atMost)] := by decide +kernel
theorem fig_reg_80_3_amounts : n_reg_80_3.amounts.map Amount.fig = [(10, .percent, .atMost)] := by decide +kernel
theorem fig_reg_80_4_amounts : n_reg_80_4.amounts.map Amount.fig = [(10, .percent, .atMost)] := by decide +kernel
theorem fig_reg_81_1_amounts : n_reg_81_1.amounts.map Amount.fig = [(20, .percent, .atMost)] := by decide +kernel
theorem fig_reg_81_2_amounts : n_reg_81_2.amounts.map Amount.fig = [(50000000, .qar, .moreThan)] := by decide +kernel

/-! The figures as literals, for `omega` and `decide`. -/

theorem tenderBondPct_eq : tenderBondPct = 5 := by decide +kernel
theorem tenderBondItemPct_eq : tenderBondItemPct = 5 := by decide +kernel
theorem headTenderWaiverBelow_eq : headTenderWaiverBelow = 500000 := by decide +kernel
theorem tenderBondValidity_eq : tenderBondValidity = 120 := by decide +kernel
theorem perfBondPct_eq : perfBondPct = 10 := by decide +kernel
theorem headPerfWaiverBelow_eq : headPerfWaiverBelow = 500000 := by decide +kernel
theorem perfBondDays_eq : perfBondDays = 15 := by decide +kernel
theorem perfBondDaysForeign_eq : perfBondDaysForeign = 20 := by decide +kernel
theorem perfBondExtMax_eq : perfBondExtMax = 5 := by decide +kernel
theorem bidValidity_eq : bidValidity = 90 := by decide +kernel
theorem bidValidityExtMax_eq : bidValidityExtMax = 10 := by decide +kernel
theorem microBondCap_eq : microBondCap = 1000000 := by decide +kernel
theorem storagePctPerDay_eq : storagePctPerDay = 1 := by decide +kernel
theorem storageMaxDays_eq : storageMaxDays = 30 := by decide +kernel
theorem delayCapPct_eq : delayCapPct = 10 := by decide +kernel
theorem partialDelayCapPct_eq : partialDelayCapPct = 10 := by decide +kernel
theorem variationBandPct_eq : variationBandPct = 20 := by decide +kernel
theorem ministerAbove_eq : ministerAbove = 50000000 := by decide +kernel

/-! ## Who holds the power: actors read from the norms

The models below give each power to an actor. These pin the model's choice to the norm. -/

theorem actors :
    n_reg_18_4.actor = .head ∧          -- the tender-bond waiver
    n_reg_21_6.actor = .head ∧          -- the performance-bond waiver
    n_reg_81_1.actor = .head ∧          -- variation within the band
    n_reg_81_4.actor = .head ∧          -- urgent construction increase above the band
    n_reg_81_5.actor = .govBody ∧       -- decrease above the band
    n_reg_81_2.kind = .duty ∧ n_reg_81_10.kind = .prohibition := by
  decide +kernel

end QP.Semantics
