/-!
# QPLean.Core.Graph: no loops, by rank certificate

A precedence relation (A is an exception to B, A overrides B) must not loop: a provision
cannot, through a chain of exceptions, be an exception to itself. The generator proposes a
rank for every node; the kernel checks that every edge goes strictly down in rank, and
`acyclic_of_rankOk` turns that one Boolean check into a proof that no chain of any length
returns to its start.
-/

namespace QP

/-- `Reach E a b`: a chain of one or more links in `E` leads from `a` to `b`. -/
inductive Reach (E : List (Nat × Nat)) : Nat → Nat → Prop where
  | step {a b : Nat} : (a, b) ∈ E → Reach E a b
  | trans {a b c : Nat} : Reach E a b → Reach E b c → Reach E a c

def rankOk (E : List (Nat × Nat)) (rank : List Nat) : Bool :=
  E.all fun e => decide (rank.getD e.2 0 < rank.getD e.1 0)

theorem rank_drops (E : List (Nat × Nat)) (rank : List Nat) (h : rankOk E rank = true)
    {a b : Nat} (p : Reach E a b) : rank.getD b 0 < rank.getD a 0 := by
  induction p with
  | step he =>
      have := List.all_eq_true.mp h _ he
      simpa using this
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih2 ih1

/-- **No loops.** If every link drops in rank, no chain of links returns to its start. -/
theorem acyclic_of_rankOk (E : List (Nat × Nat)) (rank : List Nat) (h : rankOk E rank = true) :
    ∀ a, ¬ Reach E a a :=
  fun _ p => Nat.lt_irrefl _ (rank_drops E rank h p)

/-- The links that fail the rank check (empty exactly when the certificate holds). -/
def rankFaults (E : List (Nat × Nat)) (rank : List Nat) : List (Nat × Nat) :=
  E.filter fun e => !decide (rank.getD e.2 0 < rank.getD e.1 0)

theorem rankOk_of_no_faults (E : List (Nat × Nat)) (rank : List Nat) (h : rankFaults E rank = []) :
    rankOk E rank = true := by
  unfold rankFaults at h
  unfold rankOk
  rw [List.filter_eq_nil_iff] at h
  apply List.all_eq_true.mpr
  intro e he
  simpa using h e he

end QP
