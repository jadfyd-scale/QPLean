import QPLean.Semantics.Figures

/-!
# QPLean.Semantics.Fines: delay fines and storage charges (Reg. Arts. 78, 80)

Figures come from `Figures`. The Regulation states only caps on delay fines. Neither ¶1.1 nor
¶1.2 of Art. 80 states a daily rate (an encoder's drafting candidate), so the daily fine is a
parameter `perDay`, which the contract fixes.

* reg-80.3 (¶1.1): a fine «عن كل يوم أو جزء من اليوم», capped at `delayCapPct` (10%) of the
  total contract value. A started day counts as a day, so delay is counted in whole days,
  rounded up.
* reg-80.4 (¶1.2): where the parts are not linked, a fine per day of delay, capped at
  `partialDelayCapPct` (10%) of the value of the late part.
* reg-80.5: imposed without warning, notice or proof of damage (no condition to model).
* reg-78.2: storage at `storagePctPerDay` (1%) of the rejected items' value per day of delay,
  for at most `storageMaxDays` (30) days.
-/

namespace QP.Semantics

/-- reg-80.3: the fine for `days` of delay on the whole contract. -/
def delayFine (perDay days contractValue : Nat) : Nat :=
  min (perDay * days) (contractValue * delayCapPct / 100)

/-- reg-80.4: the fine for `days` of delay on a part worth `lateValue`. -/
def partialDelayFine (perDay days lateValue : Nat) : Nat :=
  min (perDay * days) (lateValue * partialDelayCapPct / 100)

/-- ¶1.1 counts «each day or part of a day»: delay in hours, charged in started days. -/
def daysCharged (hoursLate : Nat) : Nat := (hoursLate + 23) / 24

theorem delayFine_le_cap (p d v : Nat) : 10 * delayFine p d v ≤ v := by
  unfold delayFine; rw [delayCapPct_eq]
  have := Nat.min_le_right (p * d) (v * 10 / 100)
  have : v * 10 / 100 * 100 ≤ v * 10 := Nat.div_mul_le_self _ _
  omega

/-- More days of delay never lower the fine. -/
theorem delayFine_monotone (p d e v : Nat) (h : d ≤ e) : delayFine p d v ≤ delayFine p e v := by
  unfold delayFine
  have : p * d ≤ p * e := Nat.mul_le_mul_left p h
  omega

/-- **The partial-delay fine never exceeds the whole-contract cap.** The late part is part
    of the contract. -/
theorem partial_within_whole (p d late v : Nat) (h : late ≤ v) :
    partialDelayFine p d late ≤ v * delayCapPct / 100 := by
  unfold partialDelayFine
  rw [partialDelayCapPct_eq, delayCapPct_eq]
  have := Nat.min_le_right (p * d) (late * 10 / 100)
  have : late * 10 / 100 ≤ v * 10 / 100 := Nat.div_le_div_right (Nat.mul_le_mul_right 10 h)
  omega

/-- **One hour late is a day late** under ¶1.1. -/
theorem part_of_day_is_a_day : daysCharged 1 = 1 ∧ daysCharged 24 = 1 ∧ daysCharged 25 = 2 := by
  decide

/-- reg-78.2: storage for `daysLate` days. -/
def storageCharge (itemsValue daysLate : Nat) : Nat :=
  itemsValue * storagePctPerDay * min daysLate storageMaxDays / 100

/-- **Storage never costs more than 30% of the rejected items' value.** -/
theorem storage_le_30pc (x d : Nat) : 100 * storageCharge x d ≤ 30 * x := by
  unfold storageCharge
  rw [storagePctPerDay_eq, storageMaxDays_eq, Nat.mul_one]
  have h1 : min d 30 ≤ 30 := Nat.min_le_right _ _
  have h2 : x * min d 30 ≤ x * 30 := Nat.mul_le_mul_left x h1
  have h3 : 100 * (x * min d 30 / 100) ≤ x * min d 30 := Nat.mul_div_le _ _
  omega

end QP.Semantics
