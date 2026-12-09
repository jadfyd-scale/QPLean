import QPLean.Semantics.Figures

/-!
# QPLean.Semantics.Variations: varying a contract (Reg. Art. 81)

A contract is varied by a sequence of change orders. The norms (figures from `Figures`,
actors pinned by `Figures.actors`):

* reg-81.1 (¶1): the **Head**, on the Committee's recommendation, may increase or decrease
  quantities or volume by at most `variationBandPct` (20%) of the contract value or duration.
* reg-81.2 (¶1.4): if «مجموع التعديل بالزيادة», the total **upward** adjustment, exceeds
  `ministerAbove` (QAR 50M), the Minister must approve. The English drops "upward".
* reg-81.4 (¶2): above the band, upward, only for construction, building and infrastructure
  contracts and their consultancy, in urgent or emergency cases, with the Minister's and the
  contractor's approval and the funds available.
* reg-81.5 (¶3): above the band, downward, the **Government Body** may decide, with the
  contractor's consent. The first version of this file gave this power to the Head; the
  norm gives it to the Government Body, and no Minister is involved.
* reg-81.9 and reg-81.10 (¶5, ¶6): increases are computed separately from decreases; net
  change may not be computed and decreases may not be deducted from increases.

Reading choices, stated so a lawyer can reject them:
* The 20% band and the QAR 50M total are cumulative over the contract's change orders, each
  direction on its own (reg-81.9).
* Only the value dimension is modelled; the same limits apply to duration.
* The procedural conditions (recommendations, reasons, the controls of ¶1.1 to ¶1.5 other
  than ¶1.4) are not modelled: they constrain how, not who.
-/

namespace QP.Semantics

structure Contract where
  value : Nat          -- contract value, riyals
  construction : Bool  -- building, construction, infrastructure, or their related consultancy
  urgent : Bool        -- urgent or emergency case
  funds : Bool         -- the funds are available
  deriving Repr

structure ChangeOrder where
  amount : Nat
  up : Bool
  deriving Repr

inductive Approver where
  | head | minister | contractor | govBody
  deriving DecidableEq, Repr

/-- reg-81.9: upward adjustments, totalled on their own. -/
def upTotal (hs : List ChangeOrder) : Nat := ((hs.filter (·.up)).map (·.amount)).sum
/-- reg-81.9: downward adjustments, totalled on their own. -/
def downTotal (hs : List ChangeOrder) : Nat := ((hs.filter (!·.up)).map (·.amount)).sum

def Contract.within (k : Contract) (total : Nat) : Bool :=
  decide (100 * total ≤ variationBandPct * k.value)

/-- Who must approve change order `c`, after the earlier orders `hs`; `none` when no route
    allows it (a new tender is needed). Follows the Arabic. -/
def approvals (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) : Option (List Approver) :=
  if c.up then
    let t := upTotal (hs ++ [c])
    if k.within t then
      some (if decide (t > ministerAbove) then [.head, .minister] else [.head])  -- reg-81.1, reg-81.2
    else if k.construction && k.urgent && k.funds then
      some [.head, .minister, .contractor]                                         -- reg-81.4
    else none
  else
    if k.within (downTotal (hs ++ [c])) then some [.head]                          -- reg-81.1
    else some [.govBody, .contractor]                                              -- reg-81.5

/-- The English of ¶1.4: any total adjustment over QAR 50M, up or down. -/
def approvalsEN (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) : Option (List Approver) :=
  if !c.up && k.within (downTotal (hs ++ [c])) then
    some (if decide (downTotal (hs ++ [c]) > ministerAbove) then [.head, .minister] else [.head])
  else approvals k hs c

def needsMinister (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) : Bool :=
  ((approvals k hs c).map (·.contains .minister)).getD false

theorem Lemmas.upTotal_snoc (hs : List ChangeOrder) (c : ChangeOrder) :
    upTotal (hs ++ [c]) = upTotal hs + (if c.up then c.amount else 0) := by
  cases h : c.up <;> simp [upTotal, h]

/-- **The QAR 50M threshold cannot bite below QAR 250M.** Within the band, a contract of
    QAR 250M or less never needs the Minister: 20% of it is at most QAR 50M. -/
theorem no_minister_up_to_250M (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)
    (hv : k.value ≤ 250000000) (hb : k.within (upTotal (hs ++ [c])) = true) :
    needsMinister k hs c = false := by
  simp only [Contract.within, variationBandPct_eq, decide_eq_true_eq] at hb
  have : ¬ upTotal (hs ++ [c]) > 50000000 := by omega
  cases hu : c.up <;>
    simp [needsMinister, approvals, Contract.within, variationBandPct_eq, ministerAbove_eq, hu, this] <;>
    split <;> simp

/-- **No Minister for any decrease.** However large, a decrease never needs the Minister
    under the Arabic: above the band it is the Government Body's, with the contractor's
    consent (reg-81.5). An encoder's drafting candidate: ¶3 lets a body cut a contract by
    more than 20% with no ministerial check, while ¶2 requires one for increases. -/
theorem no_minister_for_decreases (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)
    (hd : c.up = false) : needsMinister k hs c = false := by
  simp only [needsMinister, approvals, hd, Bool.false_eq_true, ↓reduceIte]
  split <;> decide

/-- **Increases are never netted against decreases** (reg-81.10). A QAR 400M contract: +30M,
    then −10M, then +25M. The net change is 45M, under the threshold; the upward total is
    55M, over it. The third order needs the Minister. -/
theorem no_netting :
    let k : Contract := ⟨400000000, false, false, false⟩
    let hs := [ChangeOrder.mk 30000000 true, ⟨10000000, false⟩]
    let c := ChangeOrder.mk 25000000 true
    30000000 + 25000000 - 10000000 ≤ ministerAbove ∧
    approvals k hs c = some [.head, .minister] := by
  decide +kernel

/-- **No route for large increases outside urgent construction.** -/
theorem no_route_over_band (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)
    (hu : c.up = true) (hb : k.within (upTotal (hs ++ [c])) = false)
    (hc : (k.construction && k.urgent && k.funds) = false) : approvals k hs c = none := by
  simp [approvals, hu, hb, hc]

/-- **Once past QAR 50M upward, every later increase needs the Minister** (or is not
    allowed). -/
theorem minister_sticks (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)
    (hu : c.up = true) (hpast : upTotal hs > ministerAbove) (ha : approvals k hs c ≠ none) :
    needsMinister k hs c = true := by
  rw [ministerAbove_eq] at hpast
  have ht : upTotal (hs ++ [c]) > 50000000 := by rw [Lemmas.upTotal_snoc]; omega
  simp only [needsMinister, approvals, hu, ↓reduceIte, ministerAbove_eq] at ha ⊢
  by_cases hw : k.within (upTotal (hs ++ [c])) = true
  · simp [hw, ht]
  · by_cases hc : (k.construction && k.urgent && k.funds) = true
    · simp [hw, hc]
    · simp [hw, hc] at ha

/-- **Where the English and the Arabic part.** A QAR 60M reduction of a QAR 400M contract
    needs only the Head under the Arabic, but the Minister too under the English. -/
theorem en_reading_differs :
    let k : Contract := ⟨400000000, false, false, false⟩
    let c := ChangeOrder.mk 60000000 false
    approvals k [] c = some [.head] ∧ approvalsEN k [] c = some [.head, .minister] := by
  decide +kernel

end QP.Semantics
