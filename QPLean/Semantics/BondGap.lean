import QPLean.Semantics.Calendar
import QPLean.Semantics.Figures

/-!
# QPLean.Semantics.BondGap: the tender-bond gap (Reg. Arts. 19, 22, 26)

A tender bond secures a bid until the winner lodges the performance bond. The Regulation sets
the periods involved in separate norms (figures from `Figures`):

* reg-19.2: the tender bond is valid at least `tenderBondValidity` (120) **days** from the
  date fixed for the delivery of bids.
* reg-26.1: bids are valid `bidValidity` (90) **days** from the end of the submission period.
* reg-26.3: the Committee may ask bidders to extend bid validity by at most
  `bidValidityExtMax` (10) **working days**.
* reg-22.1: the winner lodges the performance bond within `perfBondDays` (15) working days
  from the day after notice of award; reg-22.3: `perfBondDaysForeign` (20) for a contractor
  from outside the State; reg-22.4: either period may be extended by at most
  `perfBondExtMax` (5) working days.

No norm in Arts. 19 or 26 requires the tender bond to be extended when bid validity is
(the encoders of reg-26 recorded this as a drafting candidate). This file proves that the
120-day floor does not cover every award the Regulation allows, and finds the least validity
that does: **139 days**.

Reading choices, stated so a lawyer can reject them:
* The award is notified on a working day within the bids' (possibly extended) validity
  (reg-69.1 and reg-22.1 are subject to «مع مراعاة مدة سريان العطاء»).
* The bond is at the Regulation's floor. An entity may require a longer validity, and doing
  so closes the gap.
* No public holidays (see `Calendar`): a holiday only widens each gap shown here.
* Law Art. 17 bis (standstill for grievances) is not modelled. If the performance-bond
  request waits for the standstill, the gap is wider still.
-/

namespace QP.Semantics

/-- One award, with every choice the Regulation leaves open. -/
structure Award where
  bidsDue : Nat      -- the date fixed for delivery of bids (= end of the submission period)
  validityExt : Nat  -- working days the Committee extended bid validity by (reg-26.3)
  notified : Nat     -- the day the winner is notified of the award
  foreign : Bool     -- contractor from outside the State (reg-22.3)
  bondExt : Nat      -- working days the performance-bond period was extended by (reg-22.4)
  deriving Repr

/-- The last day the bids are valid: days, then any extension in working days. -/
def Award.validityEnd (a : Award) : Nat := addWorkdays (a.bidsDue + bidValidity) a.validityExt

/-- The award follows the Regulation. -/
def Award.allowed (a : Award) : Bool :=
  decide (a.validityExt ≤ bidValidityExtMax) && decide (a.bondExt ≤ perfBondExtMax) &&
  decide (a.bidsDue ≤ a.notified) && decide (a.notified ≤ a.validityEnd) && isWorkday a.notified

/-- The working days the winner has to lodge the performance bond. -/
def Award.bondPeriod (a : Award) : Nat :=
  (if a.foreign then perfBondDaysForeign else perfBondDays) + a.bondExt

/-- The last day for lodging the performance bond. -/
def Award.perfBondDue (a : Award) : Nat := addWorkdays a.notified a.bondPeriod

/-- A tender bond valid for `days` from the bid deadline still secures the winner on the
    day the performance bond falls due. -/
def Award.coveredBy (a : Award) (days : Nat) : Bool := decide (a.perfBondDue ≤ a.bidsDue + days)

/-! ## Two awards the Regulation allows, uncovered by the 120-day floor -/

/-- Bids due Monday (day 1); validity extended by ten working days, to day 105; the
    winner (a Qatari contractor, no extension of the bond period) is notified that day.
    The performance bond is due on day 126, six days after a 120-day tender bond ran out. -/
def awardAfterExtension : Award := { bidsDue := 1, validityExt := 10, notified := 105, foreign := false, bondExt := 0 }

theorem gap_after_validity_extension :
    awardAfterExtension.allowed = true ∧ awardAfterExtension.coveredBy tenderBondValidity = false ∧
    awardAfterExtension.perfBondDue = 126 := by decide +kernel

/-- No validity extension; bids due Monday (day 1), the foreign winner is notified on the
    last valid day (91) and given the five-day extension: the bond is due on day 126. -/
def awardForeign : Award := { bidsDue := 1, validityExt := 0, notified := 91, foreign := true, bondExt := 5 }

theorem gap_foreign_with_extension :
    awardForeign.allowed = true ∧ awardForeign.coveredBy tenderBondValidity = false := by decide +kernel

/-! ## When the floor is enough -/

namespace Lemmas
theorem span_le_14 : ∀ k, k ≤ 10 → span k ≤ 14 := by decide
theorem span_le_28 : ∀ k, k ≤ 20 → span k ≤ 28 := by decide
theorem span_le_35 : ∀ k, k ≤ 25 → span k ≤ 35 := by decide
end Lemmas
open Lemmas

/-- The model's definitions with the figures as literals. -/
theorem allowed_iff (a : Award) : a.allowed = true ↔
    a.validityExt ≤ 10 ∧ a.bondExt ≤ 5 ∧ a.bidsDue ≤ a.notified ∧
    a.notified ≤ addWorkdays (a.bidsDue + 90) a.validityExt ∧ isWorkday a.notified = true := by
  simp [Award.allowed, Award.validityEnd, bidValidityExtMax_eq, perfBondExtMax_eq, bidValidity_eq,
    Bool.and_eq_true, and_assoc]

theorem bondPeriod_le (a : Award) : a.bondPeriod ≤ (if a.foreign then 20 else 15) + a.bondExt := by
  cases h : a.foreign <;> simp [Award.bondPeriod, h, perfBondDays_eq, perfBondDaysForeign_eq]

/-- **Covered without extensions.** If bid validity is not extended, and a foreign winner
    is not given the extra five days, the 120-day floor always outlasts the performance-bond
    deadline (no public holidays in the period). -/
theorem covered_without_extensions (a : Award) (h : a.allowed = true) (hv : a.validityExt = 0)
    (hf : a.foreign = false ∨ a.bondExt = 0) : a.coveredBy tenderBondValidity = true := by
  obtain ⟨_, hb, _, hn, _⟩ := (allowed_iff a).1 h
  rw [hv] at hn
  simp only [addWorkdays] at hn
  have hk : a.bondPeriod ≤ 20 := by
    have := bondPeriod_le a
    cases hfor : a.foreign <;> simp [hfor] at hf this <;> omega
  have hs := addWorkdays_le_span a.notified a.bondPeriod
  have := span_le_28 _ hk
  unfold Award.coveredBy Award.perfBondDue
  rw [tenderBondValidity_eq]
  apply decide_eq_true
  omega

/-! ## The least validity that always covers -/

/-- **139 days always cover.** Every award the Regulation allows has its performance bond
    due within 139 days of the bid deadline. -/
theorem covered_by_139 (a : Award) (h : a.allowed = true) : a.coveredBy 139 = true := by
  obtain ⟨hv, hb, _, hn, _⟩ := (allowed_iff a).1 h
  have h1 := addWorkdays_le_span (a.bidsDue + 90) a.validityExt
  have h2 := span_le_14 _ hv
  have hk : a.bondPeriod ≤ 25 := by
    have := bondPeriod_le a
    cases hfor : a.foreign <;> simp [hfor] at this <;> omega
  have h3 := addWorkdays_le_span a.notified a.bondPeriod
  have h4 := span_le_35 _ hk
  unfold Award.coveredBy Award.perfBondDue
  apply decide_eq_true
  omega

/-- Bids due Monday; validity extended to day 105; foreign winner notified that day and
    given the extra five days: the bond is due on day 140, the 139th day after the bid
    deadline. -/
def worstAward : Award := { bidsDue := 1, validityExt := 10, notified := 105, foreign := true, bondExt := 5 }

/-- **And 138 do not.** -/
theorem not_covered_by_138 : worstAward.allowed = true ∧ worstAward.coveredBy 138 = false := by
  decide +kernel

/-- **The minimum validity.** 139 days is the least tender-bond validity that covers every
    award the Regulation allows; the Regulation's floor (reg-19.2) is 120. -/
theorem least_cover :
    (∀ a : Award, a.allowed = true → a.coveredBy 139 = true) ∧
    (∃ a : Award, a.allowed = true ∧ a.coveredBy 138 = false) ∧
    tenderBondValidity < 139 :=
  ⟨covered_by_139, ⟨worstAward, not_covered_by_138⟩, by rw [tenderBondValidity_eq]; decide⟩

end QP.Semantics
