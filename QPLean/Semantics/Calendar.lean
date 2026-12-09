/-!
# QPLean.Semantics.Calendar: days and working days

The Regulation counts some periods in days ("ninety days", "(120) one hundred and
twenty days") and others in working days ("(15) fifteen working days"). This file
makes the difference exact.

* A **day** is a natural number, day 0 being a Sunday (for instance Sunday
  3 January 2027). Only the day of the week matters below.
* The government **working week** is Sunday to Thursday; Friday and Saturday are off.
* **Public holidays are not modelled.** A holiday can only push a working-day
  deadline later. So every *gap* proved in this library (a deadline that falls too
  late) is at least as wide on a real calendar. Every *safe* bound (a deadline
  that is never too late) holds only when no holiday falls in the period.
* "Within k working days from the next day of X" ends on `addWorkdays x k`, the
  k-th working day after day x.
-/

namespace QP.Semantics

/-- Sunday = 0, …, Thursday = 4 are working days; Friday = 5 and Saturday = 6 are not. -/
def isWorkday (d : Nat) : Bool := d % 7 < 5

/-- The first working day on or after `d` (at most two days later). -/
def nextWorkday (d : Nat) : Nat :=
  if isWorkday d then d else if isWorkday (d + 1) then d + 1 else d + 2

/-- The `k`-th working day after `d`. -/
def addWorkdays (d : Nat) : Nat → Nat
  | 0 => d
  | k + 1 => nextWorkday (addWorkdays d k + 1)

-- Helper lemmas (no rule in their statement or proof) sit in `Lemmas`.
namespace Lemmas

theorem isWorkday_add7 (d : Nat) : isWorkday (d + 7) = isWorkday d := by
  simp [isWorkday, Nat.add_mod_right]

theorem nextWorkday_add7 (d : Nat) : nextWorkday (d + 7) = nextWorkday d + 7 := by
  have h1 : isWorkday (d + 7) = isWorkday d := isWorkday_add7 d
  have h2 : isWorkday (d + 1 + 7) = isWorkday (d + 1) := isWorkday_add7 (d + 1)
  have e : d + 7 + 1 = d + 1 + 7 := by omega
  unfold nextWorkday
  rw [h1, e, h2]
  by_cases a : isWorkday d <;> by_cases b : isWorkday (d + 1) <;> simp [a, b] <;> omega

/-- The working week repeats every seven days. -/
theorem addWorkdays_add7 (d : Nat) (k : Nat) : addWorkdays (d + 7) k = addWorkdays d k + 7 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [addWorkdays]
      rw [ih, show addWorkdays d k + 7 + 1 = addWorkdays d k + 1 + 7 by omega, nextWorkday_add7]

theorem addWorkdays_mod (d : Nat) (k : Nat) : addWorkdays d k = addWorkdays (d % 7) k + 7 * (d / 7) := by
  conv => lhs; rw [← Nat.mod_add_div d 7]
  generalize d / 7 = q
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show d % 7 + 7 * (q + 1) = d % 7 + 7 * q + 7 by omega, addWorkdays_add7, ih]
      omega

end Lemmas
open Lemmas

/-- How far `k` working days can reach, from the worst day of the week. -/
def span (k : Nat) : Nat :=
  ((List.range 7).map fun r => addWorkdays r k - r).foldl max 0

/-- **Span bound.** From any day, `k` working days end at most `span k` days later. -/
theorem addWorkdays_le_span (d : Nat) (k : Nat) : addWorkdays d k ≤ d + span k := by
  have hr : d % 7 < 7 := Nat.mod_lt _ (by decide)
  have key : ∀ r, r < 7 → addWorkdays r k - r ≤ span k := by
    intro r hr
    unfold span
    have mem : addWorkdays r k - r ∈ (List.range 7).map (fun r => addWorkdays r k - r) :=
      List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
    generalize (List.range 7).map (fun r => addWorkdays r k - r) = l at mem
    have : ∀ (l : List Nat) (acc x : Nat), x ∈ l → x ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
          intro acc x h
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp h with rfl | h
          · have : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
              intro l; induction l with
              | nil => intro a; exact Nat.le_refl a
              | cons z zs ih2 => intro a; exact Nat.le_trans (Nat.le_max_left a z) (ih2 _)
            exact Nat.le_trans (Nat.le_max_right acc x) (this ys _)
          · exact ih _ _ h
    exact this l 0 _ mem
  have h1 := key (d % 7) hr
  have h2 : d % 7 ≤ addWorkdays (d % 7) k := by
    clear key h1
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
        simp only [addWorkdays, nextWorkday]
        by_cases a : isWorkday (addWorkdays (d % 7) k + 1) <;>
          by_cases b : isWorkday (addWorkdays (d % 7) k + 1 + 1) <;> simp [a, b] <;> omega
  rw [addWorkdays_mod]
  have := Nat.mod_add_div d 7
  omega

/-- The spans the Regulation's periods need (computed, then fixed by the kernel). -/
theorem Lemmas.span_values :
    span 5 = 7 ∧ span 10 = 14 ∧ span 15 = 21 ∧ span 20 = 28 ∧ span 25 = 35 := by decide

end QP.Semantics
