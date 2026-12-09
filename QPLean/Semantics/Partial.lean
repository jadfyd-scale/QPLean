import QPLean.Semantics.Answer
import QPLean.Semantics.Bonds
import QPLean.Semantics.Variations

/-!
# QPLean.Semantics.Partial: answers that say "unknown" (Bonds, Variations)

The bonds and variations models take every fact as a `Bool` or a `Nat`, so a fact nobody
stated is silently `false` or `0`. This file puts the three-valued front end of `Answer.lean`
over them. Each fact is an `Option` (`none` = not stated), and an answer is either `known a`
or `unknown ms`, where `ms` names the facts the answer turns on.

How it decides. The front end runs the total model on every **candidate completion** of the
stated facts: a stated fact keeps its value; a missing `Bool` takes both values; a missing
subject takes all four; a missing amount takes a few **representative amounts** (below). If
every candidate gives the same answer, it is `known`. Otherwise it is `unknown`, and a missing
fact is named when changing that fact alone, on some candidate, changes the answer. A fact
that never changes the answer is not named.

**Representative amounts.** Amounts are unbounded, so they cannot all be tried. They need not
be: the models compare an amount only with a few points, and between two neighbouring points
every answer is the same. So one amount from each stretch, its lowest, stands for the
stretch (`snap`, `stretch` in `Answer.lean`). The points:

* Bonds: QAR 500,000 (`headTenderWaiverBelow`, `headPerfWaiverBelow`) and QAR 1,000,000
  (`microBondCap`), all read from `Figures`. Representatives 0, 500,000 and 1,000,000.
* Variations: the model compares the running total in the order's direction (earlier orders
  plus this one, reg-81.9) with two points: QAR 50M (`ministerAbove`) and 20% of the contract
  value (`variationBandPct`). The second is **not a fixed figure**: it moves with the contract
  value, which may itself be missing. So the representatives are computed from the stated
  facts. The running totals tried are 0; 1 (with the contract value missing, any total above
  0 may fall outside the band); 50M + 1; and, when the value is stated, the first total
  outside its band. A missing earlier total or amount is set so that the running total lands
  on each of these, given the parts that are stated. A missing contract value takes 0 (every
  positive total is outside the band) and a value large enough that every candidate total is
  inside it.

This is the assumption that makes `known` safe, and it is proved, not assumed: `bond_cover`
and `variation_cover` show that every completion, with any amounts at all, gives the same
answer as some candidate. The guarantees are then the generic ones of `Answer.lean`
(`Completions.sound`, `.agrees`, `.relevant`), instantiated:

* agreement (`bond_agrees`, `variation_agrees`), for all inputs: with every fact stated, the
  answer is `known` and equals the total model;
* soundness (`bond_sound`, `variation_sound`, `variation_sound_history`), for all inputs and
  all completions: **when the front end says `known a`, every way of filling in the missing
  facts gives `a`.** That is the "decline to guess" guarantee;
* relevance (`bond_relevant`, `variation_relevant`), by `decide +kernel` over the finite
  domains `bondDomain` and `variationDomain`: an `unknown` answer names at least one fact;
  each fact it names has two completions, the same in every other fact, that get different
  answers; and each missing fact it leaves out changes no candidate's answer. So `ms` is
  exactly the set of missing facts the answer depends on, over the candidates. (A fact named
  really matters, since the two witnesses are true completions. That a fact left out matters
  for no completion at all, beyond the candidates, is not proved.)

Not modelled here, as in the models: the tender method (law-8bis.1), the Law's SME route
(law-14.1), duration changes, and amendments to the micro threshold (`SmeAmounts` is fixed to
the figure in force).
-/

namespace QP.Semantics.Partial
open QP.Semantics
open Lemmas  -- the helpers of `Answer.lean` and this file

/-- Short names, for printing answers. -/
def approverName : Approver → String
  | .head => "head" | .minister => "minister" | .contractor => "contractor" | .govBody => "govBody"

instance : ToString Approver := ⟨approverName⟩

/-! ## Bonds -/

/-- The bond questions the front end answers, for one tender and one bidder. -/
inductive BondQ where
  | headMayWaiveTender  -- reg-18.4
  | headMayWaivePerf    -- reg-21.6
  | tenderBond          -- does this bidder owe a tender bond? reg-18.1 less its exceptions
  | perfBond            -- does this bidder owe a performance bond? reg-21.2 less its exceptions
  deriving DecidableEq, Repr

/-- The total model's answer. The micro threshold is the figure in force. -/
def BondQ.eval : BondQ → Tender → Bidder → Bool
  | .headMayWaiveTender, t, _ => QP.Semantics.headMayWaiveTender t
  | .headMayWaivePerf, t, _ => QP.Semantics.headMayWaivePerf t
  | .tenderBond, t, b => tenderBondRequired {} t b
  | .perfBond, t, b => perfBondRequired {} t b

/-- The bond facts, each possibly missing. -/
structure PTender where
  value : Option Nat := none
  subject : Option Subject := none
  competition : Option Bool := none
  headWaivedTender : Option Bool := none
  headWaivedPerf : Option Bool := none
  microCompany : Option Bool := none
  deriving Repr

/-- Every fact stated. -/
def PTender.of (t : Tender) (b : Bidder) : PTender :=
  ⟨some t.value, some t.subject, some t.competition, some t.headWaivedTender,
   some t.headWaivedPerf, some b.nationalMicro⟩

def subjects : List Subject := [.consultancy, .technicalResearchMedia, .warrantyMaintenance, .other]
theorem Lemmas.mem_subjects (s : Subject) : s ∈ subjects := by cases s <;> simp [subjects]

/-- The figures the bonds model compares a tender value with, and 0: one value from each
    stretch. -/
def bondValues : List Nat := [0, headTenderWaiverBelow, microBondCap]

abbrev BCase := Tender × Bidder

def PTender.cands (p : PTender) : List BCase :=
  (opts p.value bondValues).flatMap fun v =>
  (opts p.subject subjects).flatMap fun s =>
  (opts p.competition bools).flatMap fun c =>
  (opts p.headWaivedTender bools).flatMap fun wt =>
  (opts p.headWaivedPerf bools).flatMap fun wp =>
  (opts p.microCompany bools).map fun m => (⟨v, s, c, wt, wp⟩, ⟨m⟩)

def PTender.gaps (p : PTender) : List (Fact × (BCase → List BCase)) :=
  gap p.value .tenderValue (fun x => bondValues.map fun v => ({ x.1 with value := v }, x.2)) ++
  gap p.subject .subject (fun x => subjects.map fun s => ({ x.1 with subject := s }, x.2)) ++
  gap p.competition .competition (fun x => bools.map fun c => ({ x.1 with competition := c }, x.2)) ++
  gap p.headWaivedTender .headWaivedTender
    (fun x => bools.map fun w => ({ x.1 with headWaivedTender := w }, x.2)) ++
  gap p.headWaivedPerf .headWaivedPerf
    (fun x => bools.map fun w => ({ x.1 with headWaivedPerf := w }, x.2)) ++
  gap p.microCompany .microCompany (fun x => bools.map fun m => (x.1, ⟨m⟩))

/-- `x` is a completion of `p`: it keeps every fact `p` states. -/
def PTender.admits (p : PTender) (x : BCase) : Bool :=
  p.value.all (· == x.1.value) && p.subject.all (· == x.1.subject) &&
  p.competition.all (· == x.1.competition) && p.headWaivedTender.all (· == x.1.headWaivedTender) &&
  p.headWaivedPerf.all (· == x.1.headWaivedPerf) && p.microCompany.all (· == x.2.nationalMicro)

/-- `x` and `y` are the same in every fact but `F`. -/
def bondSameBut (F : Fact) (x y : BCase) : Bool :=
  (F == .tenderValue || x.1.value == y.1.value) && (F == .subject || x.1.subject == y.1.subject) &&
  (F == .competition || x.1.competition == y.1.competition) &&
  (F == .headWaivedTender || x.1.headWaivedTender == y.1.headWaivedTender) &&
  (F == .headWaivedPerf || x.1.headWaivedPerf == y.1.headWaivedPerf) &&
  (F == .microCompany || x.2.nationalMicro == y.2.nationalMicro)

/-- The bond facts as completions, for `Answer.lean`'s front end. -/
def bondFacts : Completions PTender BCase := ⟨PTender.admits, PTender.cands, PTender.gaps, bondSameBut⟩

/-- Ask a bond question with some facts missing. -/
def bondAsk (q : BondQ) (p : PTender) : Answer Bool := bondFacts.ask (fun x => q.eval x.1 x.2) p

/-- **Every completion of `p`, with any tender value, answers as some candidate does**: the
    stated value, or the lowest value of the missing value's stretch. -/
theorem bond_cover (q : BondQ) (p : PTender) (x : BCase) (hx : p.admits x = true) :
    ∃ y ∈ p.cands, q.eval y.1 y.2 = q.eval x.1 x.2 := by
  obtain ⟨⟨v, s, c, wt, wp⟩, ⟨m⟩⟩ := x
  simp only [PTender.admits, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨hv, hs⟩, hc⟩, hwt⟩, hwp⟩, hm⟩ := hx
  refine ⟨(⟨p.value.getD (snap bondValues v), s, c, wt, wp⟩, ⟨m⟩), ?_, ?_⟩
  · simp only [PTender.cands, List.mem_flatMap, List.mem_map]
    exact ⟨_, getD_mem_opts _ _ _ (snap_mem _ _ (by simp [bondValues])),
      s, mem_opts_of_all _ _ _ hs (mem_subjects s), c, mem_opts_of_all _ _ _ hc (mem_bools c),
      wt, mem_opts_of_all _ _ _ hwt (mem_bools wt), wp, mem_opts_of_all _ _ _ hwp (mem_bools wp),
      m, mem_opts_of_all _ _ _ hm (mem_bools m), rfl⟩
  · cases hpv : p.value with
    | some w => simp_all
    | none =>
      -- The model compares the value only with its figures, so the lowest value of its
      -- stretch gets the same answer.
      have st := fun b hb => stretch bondValues v _ b (Nat.le_refl _) (snap_le _ _) hb
      have h5 := st _ (by simp [bondValues] : headTenderWaiverBelow ∈ bondValues)
      have h1 := st _ (by simp [bondValues] : microBondCap ∈ bondValues)
      rw [headTenderWaiverBelow_eq] at h5
      rw [microBondCap_eq] at h1
      have e5 : snap bondValues v < 500000 ↔ v < 500000 := by simp only [← Nat.not_le, h5]
      have e1 : snap bondValues v < 1000000 ↔ v < 1000000 := by simp only [← Nat.not_le, h1]
      cases q <;>
        simp only [Option.getD_none, BondQ.eval, headMayWaiveTender, headMayWaivePerf,
          tenderBondRequired, perfBondRequired, microExempt, headTenderWaiverBelow_eq,
          headPerfWaiverBelow_eq, microBondCap_eq, e5, e1]

/-! ### The guarantees: corollaries of `Completions` -/

/-- **Agreement.** With every fact stated, the answer is the total model's. All values. -/
theorem bond_agrees (q : BondQ) (t : Tender) (b : Bidder) :
    bondAsk q (PTender.of t b) = .known (q.eval t b) :=
  bondFacts.agrees _ _ (t, b) rfl

/-- **Soundness: decline to guess.** If the front end answers `known a`, every completion
    gives `a`, whatever the missing facts are, with any amounts. -/
theorem bond_sound (q : BondQ) (p : PTender) (a : Bool) (h : bondAsk q p = .known a)
    (x : BCase) (hx : p.admits x = true) : q.eval x.1 x.2 = a :=
  bondFacts.sound _ (bond_cover q) p a h x hx

def bondQuestions : List BondQ := [.headMayWaiveTender, .headMayWaivePerf, .tenderBond, .perfBond]

/-- Every combination of: value missing, or at or just below each figure (499,999, 500,000,
    999,999, 1,000,000); subject missing or each of the four; each `Bool` fact missing, false
    or true. 2,025 inputs, four questions each. -/
def bondDomain : List PTender :=
  [none, some 499999, some 500000, some 999999, some 1000000].flatMap fun v =>
  (none :: subjects.map some).flatMap fun s =>
  [none, some false, some true].flatMap fun c =>
  [none, some false, some true].flatMap fun wt =>
  [none, some false, some true].flatMap fun wp =>
  [none, some false, some true].map fun m => ⟨v, s, c, wt, wp, m⟩

theorem bond_exact_domain : bondDomain.all (fun p => bondQuestions.all fun q =>
    bondFacts.exact (fun x => q.eval x.1 x.2) p) = true := by
  decide +kernel

/-- **Relevance.** On every input of `bondDomain`, for every question, the facts an `unknown`
    answer names are exactly the missing facts it depends on (`Completions.relevant`). -/
theorem bond_relevant (q : BondQ) (hq : q ∈ bondQuestions) (p : PTender) (hp : p ∈ bondDomain) :
    let f := fun x : BCase => q.eval x.1 x.2
    (∀ y ∈ p.cands, p.admits y = true) ∧
    ((bondAsk q p).isKnown = false → (bondAsk q p).missing ≠ []) ∧
    (∀ F ∈ (bondAsk q p).missing, ∃ y ∈ p.cands, ∃ z,
      p.admits z = true ∧ bondSameBut F y z = true ∧ f z ≠ f y) ∧
    (∀ g ∈ p.gaps, g.1 ∉ (bondAsk q p).missing → ∀ y ∈ p.cands, ∀ z ∈ g.2 y, f z = f y) :=
  bondFacts.relevant _ p (List.all_eq_true.mp (List.all_eq_true.mp bond_exact_domain p hp) q hq)

/-! ## Variations -/

/-- A complete variation question. The earlier change orders enter only through their totals,
    each direction on its own (reg-81.9); `approvals_totals` shows nothing else of them
    matters. -/
structure VCase where
  value : Nat
  construction : Bool
  urgent : Bool
  funds : Bool
  earlierUp : Nat
  earlierDown : Nat
  amount : Nat
  up : Bool
  deriving Repr

/-- The total model's answer: who must approve the order, `none` when no route allows it. -/
def VCase.run (x : VCase) : Option (List Approver) :=
  approvals ⟨x.value, x.construction, x.urgent, x.funds⟩
    [⟨x.earlierUp, true⟩, ⟨x.earlierDown, false⟩] ⟨x.amount, x.up⟩

/-- **Only the two totals of the earlier orders matter.** -/
theorem approvals_totals (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) :
    approvals k hs c = approvals k [⟨upTotal hs, true⟩, ⟨downTotal hs, false⟩] c := by
  simp [approvals, upTotal, downTotal]

/-- The variation facts, each possibly missing. -/
structure PVariation where
  value : Option Nat := none
  construction : Option Bool := none
  urgent : Option Bool := none
  funds : Option Bool := none
  earlierUp : Option Nat := none
  earlierDown : Option Nat := none
  amount : Option Nat := none
  up : Option Bool := none
  deriving Repr

/-- Every fact stated. -/
def PVariation.of (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) : PVariation :=
  ⟨some k.value, some k.construction, some k.urgent, some k.funds,
   some (upTotal hs), some (downTotal hs), some c.amount, some c.up⟩

/-- State the earlier change orders: their totals, each direction on its own. -/
def PVariation.withHistory (p : PVariation) (hs : List ChangeOrder) : PVariation :=
  { p with earlierUp := some (upTotal hs), earlierDown := some (downTotal hs) }

/-- The running totals (earlier orders plus this one, in its direction) at which an answer can
    change: 0; 1 (above 0, a total leaves the band of a contract worth 0); `ministerAbove` + 1;
    and, when the contract value is stated, the first total outside its band. -/
def PVariation.breaks (p : PVariation) : List Nat :=
  [0, 1, ministerAbove + 1] ++
    match p.value with
    | some v => [variationBandPct * v / 100 + 1]
    | none => []

/-- A contract value whose band holds every candidate total. -/
def PVariation.big (p : PVariation) : Nat :=
  100 * (p.earlierUp.getD (ministerAbove + 1) + p.earlierDown.getD (ministerAbove + 1) +
    p.amount.getD (ministerAbove + 1))

/-- The candidates. A missing amount is set so that the running total lands on each break,
    given the parts that are stated. A missing contract value is 0 or `big`. -/
def PVariation.cands (p : PVariation) : List VCase :=
  let aK := p.amount.getD 0
  (opts p.value [0, p.big]).flatMap fun v =>
  (opts p.construction bools).flatMap fun c =>
  (opts p.urgent bools).flatMap fun u =>
  (opts p.funds bools).flatMap fun f =>
  (opts p.earlierUp (p.breaks.map (· - aK))).flatMap fun eu =>
  (opts p.earlierDown (p.breaks.map (· - aK))).flatMap fun ed =>
  (opts p.amount (p.breaks.map (· - p.earlierUp.getD 0) ++ p.breaks.map (· - p.earlierDown.getD 0))).flatMap fun a =>
  (opts p.up bools).map fun up => ⟨v, c, u, f, eu, ed, a, up⟩

def PVariation.gaps (p : PVariation) : List (Fact × (VCase → List VCase)) :=
  let aK := p.amount.getD 0
  gap p.value .contractValue (fun x => [0, p.big].map fun v => { x with value := v }) ++
  gap p.construction .construction (fun x => bools.map fun b => { x with construction := b }) ++
  gap p.urgent .urgent (fun x => bools.map fun b => { x with urgent := b }) ++
  gap p.funds .funds (fun x => bools.map fun b => { x with funds := b }) ++
  gap p.earlierUp .earlierIncreases
    (fun x => (p.breaks.map (· - aK)).map fun e => { x with earlierUp := e }) ++
  gap p.earlierDown .earlierDecreases
    (fun x => (p.breaks.map (· - aK)).map fun e => { x with earlierDown := e }) ++
  gap p.amount .orderAmount
    (fun x => (p.breaks.map (· - p.earlierUp.getD 0) ++ p.breaks.map (· - p.earlierDown.getD 0)).map
      fun a => { x with amount := a }) ++
  gap p.up .orderUp (fun x => bools.map fun b => { x with up := b })

/-- `x` is a completion of `p`. -/
def PVariation.admits (p : PVariation) (x : VCase) : Bool :=
  p.value.all (· == x.value) && p.construction.all (· == x.construction) &&
  p.urgent.all (· == x.urgent) && p.funds.all (· == x.funds) &&
  p.earlierUp.all (· == x.earlierUp) && p.earlierDown.all (· == x.earlierDown) &&
  p.amount.all (· == x.amount) && p.up.all (· == x.up)

/-- `x` and `y` are the same in every fact but `F`. -/
def variationSameBut (F : Fact) (x y : VCase) : Bool :=
  (F == .contractValue || x.value == y.value) &&
  (F == .construction || x.construction == y.construction) &&
  (F == .urgent || x.urgent == y.urgent) && (F == .funds || x.funds == y.funds) &&
  (F == .earlierIncreases || x.earlierUp == y.earlierUp) &&
  (F == .earlierDecreases || x.earlierDown == y.earlierDown) &&
  (F == .orderAmount || x.amount == y.amount) && (F == .orderUp || x.up == y.up)

/-- The variation facts as completions, for `Answer.lean`'s front end. -/
def variationFacts : Completions PVariation VCase :=
  ⟨PVariation.admits, PVariation.cands, PVariation.gaps, variationSameBut⟩

/-- Ask who must approve a change order, with some facts missing. `known none` means the law
    gives no route (a new tender is needed); `unknown ms` means a fact in `ms` is missing. -/
def variationAsk (p : PVariation) : Answer (Option (List Approver)) := variationFacts.ask VCase.run p

/-! ### Representative amounts suffice -/

namespace Lemmas

/-- A total split back into a stated part and a missing part lands between the snap and the
    true total. -/
theorem split_bounds (eo ao : Option Nat) (e a s : Nat) (he : eo.all (· == e) = true)
    (ha : ao.all (· == a) = true) (hs : s ≤ e + a) :
    s ≤ eo.getD (s - ao.getD 0) + ao.getD (if eo.isNone then 0 else s - eo.getD 0) ∧
    eo.getD (s - ao.getD 0) + ao.getD (if eo.isNone then 0 else s - eo.getD 0) ≤ e + a := by
  cases eo <;> cases ao <;> simp_all <;> omega

theorem split_le (eo ao : Option Nat) (s B : Nat) (hs : s ≤ B) :
    eo.getD (s - ao.getD 0) + ao.getD (if eo.isNone then 0 else s - eo.getD 0) ≤
      eo.getD B + ao.getD B := by
  cases eo <;> cases ao <;> simp <;> omega

end Lemmas

/-- The core of `variation_cover`, for one direction: `e` is the earlier total in the order's
    direction, `eo` what `p` states of it. -/
theorem snap_total (p : PVariation) (eo : Option Nat) (e a v : Nat)
    (he : eo.all (· == e) = true) (ha : p.amount.all (· == a) = true)
    (hv : p.value.all (· == v) = true)
    (hbig : 100 * (eo.getD (ministerAbove + 1) + p.amount.getD (ministerAbove + 1)) ≤ p.big) :
    (100 * (eo.getD (snap p.breaks (e + a) - p.amount.getD 0) +
        p.amount.getD (if eo.isNone then 0 else snap p.breaks (e + a) - eo.getD 0)) ≤
      variationBandPct *
        p.value.getD (if 100 * (e + a) ≤ variationBandPct * v then p.big else 0) ↔
      100 * (e + a) ≤ variationBandPct * v) ∧
    (ministerAbove < eo.getD (snap p.breaks (e + a) - p.amount.getD 0) +
        p.amount.getD (if eo.isNone then 0 else snap p.breaks (e + a) - eo.getD 0) ↔
      ministerAbove < e + a) := by
  have hT := split_bounds eo p.amount e a _ he ha (snap_le p.breaks (e + a))
  have hle := fun B (hB : snap p.breaks (e + a) ≤ B) => split_le eo p.amount _ B hB
  have hnone : p.value = none → snap p.breaks (e + a) ≤ ministerAbove + 1 :=
    fun h => snap_le_of _ _ _ (by simp [PVariation.breaks, h])
  generalize eo.getD (snap p.breaks (e + a) - p.amount.getD 0) +
    p.amount.getD (if eo.isNone then 0 else snap p.breaks (e + a) - eo.getD 0) = T' at hT hle ⊢
  have st := fun b (hb : b ∈ p.breaks) => stretch p.breaks (e + a) T' b hT.1 hT.2 hb
  have hM := st (ministerAbove + 1) (by simp [PVariation.breaks])
  have h1 := st 1 (by simp [PVariation.breaks])
  refine ⟨?_, by omega⟩
  rw [variationBandPct_eq]
  cases hpv : p.value with
  | some v0 =>
    have : v0 = v := by simpa [hpv] using hv
    subst this
    have hb := st _ (by simp [PVariation.breaks, hpv] : variationBandPct * v0 / 100 + 1 ∈ p.breaks)
    rw [variationBandPct_eq] at hb
    simp only [Option.getD_some]
    omega
  | none =>
    have hB := hle _ (hnone hpv)
    simp only [Option.getD_none]
    split <;> omega

/-- The candidate that stands for completion `x`: the running total in the order's direction
    moved down to its snap, split between the earlier total and the amount as `p` allows; a
    missing contract value set to 0 or `big` to keep the band test's answer. -/
def PVariation.snapCase (p : PVariation) (x : VCase) : VCase :=
  let eo := if x.up then p.earlierUp else p.earlierDown
  let e := if x.up then x.earlierUp else x.earlierDown
  let s := snap p.breaks (e + x.amount)
  let e' := eo.getD (s - p.amount.getD 0)
  { value := p.value.getD (if 100 * (e + x.amount) ≤ variationBandPct * x.value then p.big else 0),
    construction := x.construction, urgent := x.urgent, funds := x.funds,
    earlierUp := if x.up then e' else p.earlierUp.getD 0,
    earlierDown := if x.up then p.earlierDown.getD 0 else e',
    amount := p.amount.getD (if eo.isNone then 0 else s - eo.getD 0), up := x.up }

/-- **Every completion of `p`, with any amounts, answers as some candidate does.** -/
theorem variation_cover (p : PVariation) (x : VCase) (hx : p.admits x = true) :
    p.snapCase x ∈ p.cands ∧ (p.snapCase x).run = x.run := by
  obtain ⟨v, c, u, f, eu, ed, a, up⟩ := x
  simp only [PVariation.admits, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨hv, hc⟩, hu⟩, hf⟩, heu⟩, hed⟩, ha⟩, hup⟩ := hx
  have b0 : 0 ∈ p.breaks := by simp [PVariation.breaks]
  have z : ∀ k, 0 ∈ p.breaks.map (· - k) := fun k => List.mem_map.mpr ⟨0, b0, Nat.zero_sub k⟩
  have sm : ∀ T k, snap p.breaks T - k ∈ p.breaks.map (· - k) :=
    fun T k => List.mem_map.mpr ⟨_, snap_mem _ T b0, rfl⟩
  have hb : ∀ eo, eo = p.earlierUp ∨ eo = p.earlierDown →
      100 * (eo.getD (ministerAbove + 1) + p.amount.getD (ministerAbove + 1)) ≤ p.big := by
    rintro _ (rfl | rfl) <;> simp only [PVariation.big] <;> omega
  have mc : ∀ y : VCase, y.value ∈ opts p.value [0, p.big] →
      y.earlierUp ∈ opts p.earlierUp (p.breaks.map (· - p.amount.getD 0)) →
      y.earlierDown ∈ opts p.earlierDown (p.breaks.map (· - p.amount.getD 0)) →
      y.amount ∈ opts p.amount
        (p.breaks.map (· - p.earlierUp.getD 0) ++ p.breaks.map (· - p.earlierDown.getD 0)) →
      y.construction = c → y.urgent = u → y.funds = f → y.up = up → y ∈ p.cands := by
    intro y h1 h5 h6 h7 h2 h3 h4 h8
    simp only [PVariation.cands, List.mem_flatMap, List.mem_map]
    exact ⟨_, h1, _, h2 ▸ mem_opts_of_all _ _ _ hc (mem_bools _), _,
      h3 ▸ mem_opts_of_all _ _ _ hu (mem_bools _), _, h4 ▸ mem_opts_of_all _ _ _ hf (mem_bools _),
      _, h5, _, h6, _, h7, _, h8 ▸ mem_opts_of_all _ _ _ hup (mem_bools _), rfl⟩
  cases up
  · have key := snap_total p p.earlierDown ed a v hed ha hv (hb _ (.inr rfl))
    simp only [PVariation.snapCase, Bool.false_eq_true, ↓reduceIte]
    refine ⟨mc _ (getD_mem_opts _ _ _ (by split <;> simp)) (getD_mem_opts _ _ _ (z _))
      (getD_mem_opts _ _ _ (sm _ _)) (getD_mem_opts _ _ _ (by split <;> simp_all)) rfl rfl rfl rfl, ?_⟩
    simp only [Option.isNone_iff_eq_none] at key
    simp [VCase.run, approvals, downTotal, Contract.within, key.1]
  · have key := snap_total p p.earlierUp eu a v heu ha hv (hb _ (.inl rfl))
    simp only [PVariation.snapCase, ↓reduceIte]
    refine ⟨mc _ (getD_mem_opts _ _ _ (by split <;> simp)) (getD_mem_opts _ _ _ (sm _ _))
      (getD_mem_opts _ _ _ (z _)) (getD_mem_opts _ _ _ (by split <;> simp_all)) rfl rfl rfl rfl, ?_⟩
    simp only [Option.isNone_iff_eq_none] at key
    simp [VCase.run, approvals, upTotal, Contract.within, key.1, key.2]

/-! ### The guarantees: corollaries of `Completions` -/

/-- **Agreement.** With every fact stated, the answer is the total model's. All amounts, any
    history. -/
theorem variation_agrees (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) :
    variationAsk (PVariation.of k hs c) = .known (approvals k hs c) := by
  rw [approvals_totals]
  exact variationFacts.agrees _ _
    ⟨k.value, k.construction, k.urgent, k.funds, upTotal hs, downTotal hs, c.amount, c.up⟩ rfl

/-- **Soundness: decline to guess.** If the front end answers `known a`, every completion
    gives `a`, whatever the missing facts are, with any amounts. -/
theorem variation_sound (p : PVariation) (a : Option (List Approver))
    (h : variationAsk p = .known a) (x : VCase) (hx : p.admits x = true) : x.run = a :=
  variationFacts.sound _ (fun p x hx => ⟨_, variation_cover p x hx⟩) p a h x hx

/-- The same, stated on the model: any contract, any list of earlier orders, any order that
    keeps the stated facts gets the answer `a`. -/
theorem variation_sound_history (p : PVariation) (a : Option (List Approver))
    (h : variationAsk p = .known a) (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)
    (hx : p.admits ⟨k.value, k.construction, k.urgent, k.funds, upTotal hs, downTotal hs,
      c.amount, c.up⟩ = true) : approvals k hs c = a := by
  rw [approvals_totals]; exact variationFacts.sound _ (fun p x hx => ⟨_, variation_cover p x hx⟩) p a h _ hx

/-- Two blocks, to keep the kernel's work small. Amounts missing or not: construction, urgent
    and funds all true or all false; contract value missing, QAR 100M or 400M; earlier
    increases missing, 0, 30M or 60M; earlier decreases missing or 10M; amount missing or 25M;
    direction missing, up or down (288 inputs). Conditions missing or not: each of
    construction, urgent and funds missing, false or true; contract value 100M or 400M;
    earlier orders +30M and −10M; amount 25M; direction missing, up or down (162 inputs). -/
def variationDomain : List PVariation :=
  ([true, false].flatMap fun b =>
    [none, some 100000000, some 400000000].flatMap fun v =>
    [none, some 0, some 30000000, some 60000000].flatMap fun eu =>
    [none, some 10000000].flatMap fun ed =>
    [none, some 25000000].flatMap fun a =>
    [none, some true, some false].map fun up => ⟨v, some b, some b, some b, eu, ed, a, up⟩) ++
  ([some 100000000, some 400000000].flatMap fun v =>
    [none, some false, some true].flatMap fun c =>
    [none, some false, some true].flatMap fun u =>
    [none, some false, some true].flatMap fun f =>
    [none, some true, some false].map fun up =>
      ⟨v, c, u, f, some 30000000, some 10000000, some 25000000, up⟩)

theorem variation_exact_domain : variationDomain.all (variationFacts.exact VCase.run) = true := by
  decide +kernel

/-- **Relevance.** On every input of `variationDomain`, the facts an `unknown` answer names
    are exactly the missing facts it depends on (`Completions.relevant`). -/
theorem variation_relevant (p : PVariation) (hp : p ∈ variationDomain) :
    (∀ y ∈ p.cands, p.admits y = true) ∧
    ((variationAsk p).isKnown = false → (variationAsk p).missing ≠ []) ∧
    (∀ F ∈ (variationAsk p).missing, ∃ y ∈ p.cands, ∃ z,
      p.admits z = true ∧ variationSameBut F y z = true ∧ z.run ≠ y.run) ∧
    (∀ g ∈ p.gaps, g.1 ∉ (variationAsk p).missing → ∀ y ∈ p.cands, ∀ z ∈ g.2 y, z.run = y.run) :=
  variationFacts.relevant _ p (List.all_eq_true.mp variation_exact_domain p hp)

end QP.Semantics.Partial
