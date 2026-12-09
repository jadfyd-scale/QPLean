/-!
# QPLean.Semantics.Answer: answers that say "unknown", for any model

A model takes every fact as given. To let a fact be missing, a front end runs the model on
every **candidate completion** of the facts stated. If every candidate gets the same answer it
is `known a`; otherwise it is `unknown ms`, naming each missing fact that, changed alone on some
candidate, changes the answer.

This file holds what does not depend on the model: `Answer`, the engine `judge`, the record
`Completions` that a model supplies (its candidates, how to vary each missing fact, which full
cases complete a partial one), and the three guarantees, proved once:

* `Completions.sound`: if the candidates stand for every completion (`Covers`), a `known a`
  answer is the model's answer on every completion;
* `Completions.agrees`: with every fact stated (one candidate), the answer is the model's;
* `Completions.relevant`: where the Boolean check `exact` passes, an `unknown` answer names
  exactly the missing facts the answer depends on, over the candidates.

A new model adds its facts to `Fact`, builds a `Completions`, proves `Covers` for its
questions, and gets the three as corollaries (see `Partial.lean` for bonds and variations).
The `snap` lemmas help with `Covers` when a fact is an unbounded amount the model only
compares with a few points. Lemmas that mention no rule sit in the `Lemmas` sub-namespace.
-/

namespace QP.Semantics.Partial

/-- The facts the models read. -/
inductive Fact where
  -- Bonds (Reg. Arts. 18, 21, 108 bis)
  | tenderValue       -- the operation's estimated value
  | subject           -- consultancy, technical/research/media, warranty and maintenance, other
  | competition       -- the operation is a Competition (Law Art. 7)
  | headWaivedTender  -- the Head waived the tender bond before tendering (reg-18.4)
  | headWaivedPerf    -- the Head waived the performance bond before tendering (reg-21.6)
  | microCompany      -- the bidder is a national micro-sized company (reg-108bis.1)
  -- Variations (Reg. Art. 81)
  | contractValue     -- the contract value
  | construction      -- building, construction, infrastructure or related consultancy
  | urgent            -- an urgent or emergency case
  | funds             -- the funds are available
  | earlierIncreases  -- total of the earlier upward change orders (reg-81.9)
  | earlierDecreases  -- total of the earlier downward change orders (reg-81.9)
  | orderAmount       -- this change order's amount
  | orderUp           -- this change order's direction: up or down
  deriving DecidableEq, Repr

def Fact.name : Fact → String
  | .tenderValue => "tenderValue" | .subject => "subject" | .competition => "competition"
  | .headWaivedTender => "headWaivedTender" | .headWaivedPerf => "headWaivedPerf"
  | .microCompany => "microCompany" | .contractValue => "contractValue"
  | .construction => "construction" | .urgent => "urgent" | .funds => "funds"
  | .earlierIncreases => "earlierIncreases" | .earlierDecreases => "earlierDecreases"
  | .orderAmount => "orderAmount" | .orderUp => "orderUp"

instance : ToString Fact := ⟨Fact.name⟩

/-- An answer, or the facts it is waiting for. -/
inductive Answer (α : Type) where
  | known (a : α)
  | unknown (missing : List Fact)
  deriving DecidableEq

instance [ToString α] : ToString (Answer α) where
  toString
    | .known a => s!"known {a}"
    | .unknown ms => s!"unknown {ms}"

instance [ToString α] : Repr (Answer α) := ⟨fun a _ => toString a⟩

def Answer.missing {α : Type} : Answer α → List Fact
  | .known _ => []
  | .unknown ms => ms

def Answer.isKnown {α : Type} : Answer α → Bool
  | .known _ => true
  | .unknown _ => false

/-! ## The engine -/

/-- The candidates for one fact: its value if stated, else the given list. -/
def opts {β : Type} : Option β → List β → List β
  | some x, _ => [x]
  | none, l => l

/-- Run `f` on every candidate. `known` if they all agree. Otherwise `unknown`, naming each
    missing fact `F` for which some candidate `y` and some `z ∈ vary y` (y with `F` alone
    changed) get different answers. -/
def judge {X α : Type} [DecidableEq α] (f : X → α) (cands : List X)
    (gaps : List (Fact × (X → List X))) : Answer α :=
  match cands with
  | [] => .unknown []
  | x :: _ =>
    if cands.all (fun y => f y = f x) then .known (f x)
    else .unknown (gaps.filterMap fun (F, vary) =>
      if cands.any (fun y => (vary y).any (fun z => f z ≠ f y)) then some F else none)

/-- A missing fact, with how to vary it; nothing for a stated fact. -/
def gap {X β : Type} (o : Option β) (F : Fact) (vary : X → List X) : List (Fact × (X → List X)) :=
  if o.isNone then [(F, vary)] else []

-- Helper lemmas (no rule in their statement or proof) sit in `Lemmas`.
namespace Lemmas

theorem judge_known {X α : Type} [DecidableEq α] (f : X → α) (cands : List X)
    (gaps : List (Fact × (X → List X))) (a : α) (h : judge f cands gaps = .known a) :
    ∀ y ∈ cands, f y = a := by
  unfold judge at h
  split at h
  · cases h
  · split at h
    · rename_i hall
      cases h
      intro y hy
      simpa using (List.all_eq_true.mp hall) y hy
    · cases h

end Lemmas
open Lemmas

/-! ## Completions: what a model supplies -/

/-- How partial facts `P` (each fact an `Option`) are completed to full cases `X`. -/
structure Completions (P X : Type) where
  /-- `x` is a completion of `p`: it keeps every fact `p` states. -/
  admits : P → X → Bool
  /-- The candidate completions the front end tries. -/
  cands : P → List X
  /-- Each missing fact, with how to vary it alone on a candidate. -/
  gaps : P → List (Fact × (X → List X))
  /-- `y` and `z` are the same in every fact but `F`. -/
  sameBut : Fact → X → X → Bool

namespace Completions
variable {P X α : Type} [DecidableEq α] (C : Completions P X) (f : X → α)

/-- Ask the model `f` with some facts missing. -/
def ask (p : P) : Answer α := judge f (C.cands p) (C.gaps p)

/-- The candidates stand for every completion: each completion gets some candidate's answer.
    The one model-specific fact soundness needs. -/
def Covers : Prop := ∀ p x, C.admits p x = true → ∃ y ∈ C.cands p, f y = f x

/-- **Soundness: decline to guess.** If the answer is `known a`, every completion gives `a`. -/
theorem sound (hc : C.Covers f) (p : P) (a : α) (h : C.ask f p = .known a) (x : X)
    (hx : C.admits p x = true) : f x = a := by
  obtain ⟨y, hy, he⟩ := hc p x hx
  rw [← he]; exact judge_known _ _ _ a h y hy

/-- **Agreement.** With one candidate (every fact stated), the answer is the model's. -/
theorem agrees (p : P) (x : X) (h : C.cands p = [x]) : C.ask f p = .known (f x) := by
  simp [ask, judge, h]

/-- The relevance checks, as a `Bool` the kernel evaluates fast; `relevant` says what they
    mean. -/
def exact (p : P) : Bool :=
  let r := C.ask f p
  (C.cands p).all (C.admits p) && (r.isKnown || !r.missing.isEmpty) &&
  r.missing.all (fun F => (C.gaps p).any (·.1 == F)) &&
  (C.gaps p).all fun g =>
    if r.missing.contains g.1 then
      (C.cands p).any fun y => (g.2 y).any fun z =>
        decide (f z ≠ f y) && C.admits p z && C.sameBut g.1 y z
    else (C.cands p).all fun y => (g.2 y).all fun z => decide (f z = f y)

/-- **Relevance**, where `exact` passes. Every candidate is a completion. An `unknown` answer
    names some fact. Each named fact `F` has a candidate `y` and a completion `z`, the same as
    `y` in every fact but `F`, with different answers. And a missing fact not named, set to any
    of its candidate values on any candidate, changes no answer. -/
theorem relevant (p : P) (h : C.exact f p = true) :
    (∀ y ∈ C.cands p, C.admits p y = true) ∧
    ((C.ask f p).isKnown = false → (C.ask f p).missing ≠ []) ∧
    (∀ F ∈ (C.ask f p).missing, ∃ y ∈ C.cands p, ∃ z,
      C.admits p z = true ∧ C.sameBut F y z = true ∧ f z ≠ f y) ∧
    (∀ g ∈ C.gaps p, g.1 ∉ (C.ask f p).missing → ∀ y ∈ C.cands p, ∀ z ∈ g.2 y, f z = f y) := by
  simp only [exact, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hadm, hne⟩, hms⟩, hg⟩ := h
  refine ⟨hadm, fun hk => hne.resolve_left (by simp [hk]), ?_, ?_⟩
  · intro F hF
    obtain ⟨g, hg1, rfl⟩ := hms F hF
    have := hg g hg1
    simp only [List.contains_iff_mem, hF, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at this
    obtain ⟨y, hy, z, -, ⟨hd, hz⟩, hs⟩ := this
    exact ⟨y, hy, z, hz, hs, hd⟩
  · intro g hg1 hn y hy z hz
    have := hg g hg1
    simp only [List.contains_iff_mem, hn, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at this
    exact this y hy z hz

end Completions

/-! ## Tools for `Covers` -/

def bools : List Bool := [false, true]

namespace Lemmas

theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

theorem mem_opts_of_all {β : Type} [BEq β] [LawfulBEq β] (o : Option β) (l : List β) (v : β)
    (h : o.all (· == v) = true) (hl : v ∈ l) : v ∈ opts o l := by
  cases o <;> simp_all [opts]

theorem getD_mem_opts {β : Type} (o : Option β) (d : β) (l : List β) (h : d ∈ l) :
    o.getD d ∈ opts o l := by
  cases o <;> simp [opts, h]

end Lemmas

/-! ### Representative amounts

A model that compares an amount only with the points `bs` gives the same answer for `T` and
for `snap bs T`, the largest point at or below `T`: between the two, every comparison with a
point comes out the same (`stretch`). So the points (with 0) stand for every amount. -/

/-- The largest of `bs` at or below `T`, or 0. -/
def snap : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, T => if b ≤ T then max b (snap bs T) else snap bs T

namespace Lemmas

theorem snap_le (bs : List Nat) (T : Nat) : snap bs T ≤ T := by
  induction bs with
  | nil => simp [snap]
  | cons b bs ih => simp only [snap]; split <;> omega

theorem le_snap (bs : List Nat) (T b : Nat) (hb : b ∈ bs) (h : b ≤ T) : b ≤ snap bs T := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    simp only [snap]
    rcases List.mem_cons.mp hb with rfl | hb
    · simp only [h, ↓reduceIte]; omega
    · have := ih hb; split <;> omega

theorem snap_le_of (bs : List Nat) (T B : Nat) (h : ∀ b ∈ bs, b ≤ B) : snap bs T ≤ B := by
  induction bs with
  | nil => simp [snap]
  | cons b bs ih =>
    have hb := h b (by simp)
    have := ih (fun c hc => h c (by simp [hc]))
    simp only [snap]; split <;> omega

theorem snap_zero_or_mem (bs : List Nat) (T : Nat) : snap bs T = 0 ∨ snap bs T ∈ bs := by
  induction bs with
  | nil => simp [snap]
  | cons b bs ih =>
    simp only [snap]
    split
    · rcases Nat.le_total b (snap bs T) with h | h
      · rw [Nat.max_eq_right h]; rcases ih with h' | h' <;> simp [h']
      · rw [Nat.max_eq_left h]; simp
    · rcases ih with h' | h' <;> simp [h']

theorem snap_mem (bs : List Nat) (T : Nat) (h0 : 0 ∈ bs) : snap bs T ∈ bs :=
  (snap_zero_or_mem bs T).elim (fun h => h ▸ h0) id

/-- Between the snap of `T` and `T`, every comparison with a point comes out the same. -/
theorem stretch (bs : List Nat) (T T' b : Nat) (h1 : snap bs T ≤ T') (h2 : T' ≤ T) (hb : b ∈ bs) :
    b ≤ T' ↔ b ≤ T :=
  ⟨fun h => Nat.le_trans h h2, fun h => Nat.le_trans (le_snap bs T b hb h) h1⟩

end Lemmas

end QP.Semantics.Partial
