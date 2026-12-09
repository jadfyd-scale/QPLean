import QPLean.Semantics.Bonds
import QPLean.Semantics.Variations

/-!
# QPLean.Semantics.Partial: answers that say "unknown" (Bonds, Variations)

The bonds and variations models take every fact as a `Bool` or a `Nat`, so a fact nobody
stated is silently `false` or `0`. This file puts a three-valued front end over them. Each
fact is an `Option` (`none` = not stated), and an answer is either `known a` or
`unknown ms`, where `ms` names the facts the answer turns on.

How it decides. The front end runs the total model on every **candidate completion** of the
stated facts: a stated fact keeps its value; a missing `Bool` takes both values; a missing
subject takes all four; a missing amount takes a few **representative amounts** (below). If
every candidate gives the same answer, it is `known`. Otherwise it is `unknown`, and a missing
fact is named when changing that fact alone, on some candidate, changes the answer. A fact
that never changes the answer is not named.

**Representative amounts.** Amounts are unbounded, so they cannot all be tried. They need not
be: the models compare an amount only with a few points, and between two neighbouring points
every answer is the same. So one amount from each stretch, its lowest, stands for the
stretch. The points:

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

This is the assumption that makes `known` safe, and it is proved, not assumed: `bond_snap`
and `variation_cover` show that every completion, with any amounts at all, gives the same
answer as some candidate. So `bond_sound` and `variation_sound` hold for all amounts:
**when the front end says `known a`, every way of filling in the missing facts gives `a`.**
That is the "decline to guess" guarantee.

Theorems:
* agreement (`bond_agrees`, `variation_agrees`), for all inputs: with every fact stated, the
  answer is `known` and equals the total model;
* soundness (`bond_sound`, `variation_sound`, `variation_sound_history`), for all inputs and
  all completions;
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

/-- The facts the two models read. -/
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

/-- Short names, for printing answers. -/
def approverName : Approver → String
  | .head => "head" | .minister => "minister" | .contractor => "contractor" | .govBody => "govBody"

instance : ToString Approver := ⟨approverName⟩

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

def Answer.missing {α : Type} : Answer α → List Fact
  | .known _ => []
  | .unknown ms => ms

def Answer.isKnown {α : Type} : Answer α → Bool
  | .known _ => true
  | .unknown _ => false

/-- The relevance checks, as a `Bool` the kernel evaluates fast. `exact_spec` says what they
    mean. `admits` says which cases are completions; `sameBut F y z` that `y` and `z` are the
    same in every fact but `F`. -/
def exact {X α : Type} [DecidableEq α] (f : X → α) (admits : X → Bool)
    (sameBut : Fact → X → X → Bool) (cands : List X) (gaps : List (Fact × (X → List X))) : Bool :=
  let r := judge f cands gaps
  cands.all admits && (r.isKnown || !r.missing.isEmpty) &&
  r.missing.all (fun F => gaps.any (·.1 == F)) &&
  gaps.all fun g =>
    if r.missing.contains g.1 then
      cands.any fun y => (g.2 y).any fun z => decide (f z ≠ f y) && admits z && sameBut g.1 y z
    else cands.all fun y => (g.2 y).all fun z => decide (f z = f y)

/-- What `exact` checks. Every candidate is a completion. An `unknown` answer names some
    fact. Each named fact `F` has a candidate `y` and a completion `z`, the same as `y` in
    every fact but `F`, with different answers. And a missing fact not named, set to any of
    its candidate values on any candidate, changes no answer. -/
theorem exact_spec {X α : Type} [DecidableEq α] (f : X → α) (admits : X → Bool)
    (sameBut : Fact → X → X → Bool) (cands : List X) (gaps : List (Fact × (X → List X)))
    (h : exact f admits sameBut cands gaps = true) :
    (∀ y ∈ cands, admits y = true) ∧
    ((judge f cands gaps).isKnown = false → (judge f cands gaps).missing ≠ []) ∧
    (∀ F ∈ (judge f cands gaps).missing, ∃ y ∈ cands, ∃ z,
      admits z = true ∧ sameBut F y z = true ∧ f z ≠ f y) ∧
    (∀ g ∈ gaps, g.1 ∉ (judge f cands gaps).missing → ∀ y ∈ cands, ∀ z ∈ g.2 y, f z = f y) := by
  simp only [exact, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hadm, hne⟩, hms⟩, hg⟩ := h
  refine ⟨hadm, ?_, ?_, ?_⟩
  · intro hk; rcases hne with h | h
    · simp [h] at hk
    · exact h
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

theorem judge_known {X α : Type} [DecidableEq α] (f : X → α) (cands : List X)
    (gaps : List (Fact × (X → List X))) (a : α) (h : judge f cands gaps = .known a) :
    ∀ y ∈ cands, f y = a := by
  unfold judge at h
  split at h
  · cases h
  · rename_i x xs
    split at h
    · rename_i hall
      cases h
      intro y hy
      simpa using (List.all_eq_true.mp hall) y hy
    · cases h

theorem mem_opts {β : Type} (o : Option β) (l : List β) (v : β)
    (hs : ∀ x, o = some x → x = v) (hn : o = none → v ∈ l) : v ∈ opts o l := by
  cases o with
  | none => exact hn rfl
  | some x => simp [opts, hs x rfl]

def bools : List Bool := [false, true]
theorem mem_bools (b : Bool) : b ∈ bools := by cases b <;> simp [bools]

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
theorem mem_subjects (s : Subject) : s ∈ subjects := by cases s <;> simp [subjects]

/-- One tender value from each stretch between the figures the bonds model compares with. -/
def bondValues : List Nat := [0, headTenderWaiverBelow, microBondCap]

/-- The lowest tender value in `v`'s stretch. -/
def bondSnap (v : Nat) : Nat :=
  if microBondCap ≤ v then microBondCap else if headTenderWaiverBelow ≤ v then headTenderWaiverBelow else 0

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

/-- Ask a bond question with some facts missing. -/
def bondAsk (q : BondQ) (p : PTender) : Answer Bool :=
  judge (fun x => q.eval x.1 x.2) p.cands p.gaps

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

/-! ### Representative values suffice -/

theorem bondSnap_lt_500k (v : Nat) : bondSnap v < 500000 ↔ v < 500000 := by
  unfold bondSnap; rw [microBondCap_eq, headTenderWaiverBelow_eq]; split <;> (try split) <;> omega

theorem bondSnap_lt_1M (v : Nat) : bondSnap v < 1000000 ↔ v < 1000000 := by
  unfold bondSnap; rw [microBondCap_eq, headTenderWaiverBelow_eq]; split <;> (try split) <;> omega

theorem bondSnap_mem (v : Nat) : bondSnap v ∈ bondValues := by
  unfold bondSnap bondValues; split <;> (try split) <;> simp

/-- **The bonds model only compares the value with its figures.** Moving a tender value to the
    lowest value of its stretch changes no answer. -/
theorem bond_snap (q : BondQ) (t : Tender) (b : Bidder) :
    q.eval { t with value := bondSnap t.value } b = q.eval t b := by
  cases q <;>
    simp only [BondQ.eval, headMayWaiveTender, headMayWaivePerf, tenderBondRequired,
      perfBondRequired, microExempt, headTenderWaiverBelow_eq, headPerfWaiverBelow_eq,
      microBondCap_eq,
      bondSnap_lt_500k, bondSnap_lt_1M]

/-- Every completion of `p`, with any tender value, answers as some candidate does. -/
theorem bond_cover (q : BondQ) (p : PTender) (x : BCase) (hx : p.admits x = true) :
    ∃ y ∈ p.cands, q.eval y.1 y.2 = q.eval x.1 x.2 := by
  obtain ⟨⟨v, s, c, wt, wp⟩, ⟨m⟩⟩ := x
  simp only [PTender.admits, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨hv, hs⟩, hc⟩, hwt⟩, hwp⟩, hm⟩ := hx
  let v' := if p.value.isSome then v else bondSnap v
  refine ⟨(⟨v', s, c, wt, wp⟩, ⟨m⟩), ?_, ?_⟩
  · simp only [PTender.cands, List.mem_flatMap, List.mem_map]
    have opt : ∀ {β : Type} [BEq β] [LawfulBEq β] (o : Option β) (y : β),
        o.all (· == y) = true → ∀ z, o = some z → z = y := by
      intro β _ _ o y h z hz; subst hz; simpa using h
    refine ⟨v', ?_, s, ?_, c, ?_, wt, ?_, wp, ?_, m, ?_, rfl⟩
    · apply mem_opts
      · intro z hz; have := opt _ _ hv z hz; simp [v', hz, this]
      · intro hn; simp [v', hn, bondSnap_mem]
    · exact mem_opts _ _ _ (opt _ _ hs) (fun _ => mem_subjects s)
    · exact mem_opts _ _ _ (opt _ _ hc) (fun _ => mem_bools c)
    · exact mem_opts _ _ _ (opt _ _ hwt) (fun _ => mem_bools wt)
    · exact mem_opts _ _ _ (opt _ _ hwp) (fun _ => mem_bools wp)
    · exact mem_opts _ _ _ (opt _ _ hm) (fun _ => mem_bools m)
  · by_cases h : p.value.isSome
    · simp [v', h]
    · simpa [v', h] using bond_snap q ⟨v, s, c, wt, wp⟩ ⟨m⟩

/-! ### The guarantees -/

/-- **Agreement.** With every fact stated, the answer is the total model's. All values. -/
theorem bond_agrees (q : BondQ) (t : Tender) (b : Bidder) :
    bondAsk q (PTender.of t b) = .known (q.eval t b) := by
  simp [bondAsk, judge, PTender.of, PTender.cands, opts]

/-- **Soundness: decline to guess.** If the front end answers `known a`, every completion
    gives `a`, whatever the missing facts are, with any amounts. -/
theorem bond_sound (q : BondQ) (p : PTender) (a : Bool) (h : bondAsk q p = .known a)
    (x : BCase) (hx : p.admits x = true) : q.eval x.1 x.2 = a := by
  obtain ⟨y, hy, he⟩ := bond_cover q p x hx
  rw [← he]; exact judge_known _ _ _ a h y hy

/-! ### Relevance, over a finite domain -/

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

def bondExact (q : BondQ) (p : PTender) : Bool :=
  exact (fun x => q.eval x.1 x.2) p.admits bondSameBut p.cands p.gaps

theorem bond_exact_domain : bondDomain.all (fun p => bondQuestions.all (bondExact · p)) = true := by
  decide +kernel

/-- **Relevance.** On every input of `bondDomain`, for every question, the facts an `unknown`
    answer names are exactly the missing facts it depends on (`exact_spec`). -/
theorem bond_relevant (q : BondQ) (hq : q ∈ bondQuestions) (p : PTender) (hp : p ∈ bondDomain) :
    let f := fun x : BCase => q.eval x.1 x.2
    (∀ y ∈ p.cands, p.admits y = true) ∧
    ((bondAsk q p).isKnown = false → (bondAsk q p).missing ≠ []) ∧
    (∀ F ∈ (bondAsk q p).missing, ∃ y ∈ p.cands, ∃ z,
      p.admits z = true ∧ bondSameBut F y z = true ∧ f z ≠ f y) ∧
    (∀ g ∈ p.gaps, g.1 ∉ (bondAsk q p).missing → ∀ y ∈ p.cands, ∀ z ∈ g.2 y, f z = f y) := by
  have h := List.all_eq_true.mp bond_exact_domain p hp
  exact exact_spec _ _ _ _ _ (List.all_eq_true.mp h q hq)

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

theorem downTotal_snoc (hs : List ChangeOrder) (c : ChangeOrder) :
    downTotal (hs ++ [c]) = downTotal hs + (if c.up then 0 else c.amount) := by
  cases h : c.up <;> simp [downTotal, h]

theorem upTotal_pair (u d : Nat) : upTotal [⟨u, true⟩, ⟨d, false⟩] = u := by simp [upTotal]
theorem downTotal_pair (u d : Nat) : downTotal [⟨u, true⟩, ⟨d, false⟩] = d := by simp [downTotal]

/-- **Only the two totals of the earlier orders matter.** -/
theorem approvals_totals (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) :
    approvals k hs c = approvals k [⟨upTotal hs, true⟩, ⟨downTotal hs, false⟩] c := by
  simp only [approvals, upTotal_snoc, downTotal_snoc, upTotal_pair, downTotal_pair]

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

/-- Ask who must approve a change order, with some facts missing. `known none` means the law
    gives no route (a new tender is needed); `unknown ms` means a fact in `ms` is missing. -/
def variationAsk (p : PVariation) : Answer (Option (List Approver)) :=
  judge VCase.run p.cands p.gaps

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

/-! ### Representative amounts suffice -/

/-- The largest of `bs` at or below `T`, or 0. -/
def snap : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, T => if b ≤ T then max b (snap bs T) else snap bs T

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

theorem snap_mem (bs : List Nat) (T : Nat) (h0 : 0 ∈ bs) : snap bs T ∈ bs := by
  rcases snap_zero_or_mem bs T with h | h
  · rw [h]; exact h0
  · exact h

theorem snap_le_of (bs : List Nat) (T B : Nat) (h : ∀ b ∈ bs, b ≤ B) : snap bs T ≤ B := by
  induction bs with
  | nil => simp [snap]
  | cons b bs ih =>
    have hb := h b (by simp)
    have := ih (fun c hc => h c (by simp [hc]))
    simp only [snap]; split <;> omega

/-- Between the snap of `T` and `T`, every comparison with a break comes out the same. -/
theorem stretch (bs : List Nat) (T T' b : Nat) (h1 : snap bs T ≤ T') (h2 : T' ≤ T) (hb : b ∈ bs) :
    b ≤ T' ↔ b ≤ T :=
  ⟨fun h => Nat.le_trans h h2, fun h => Nat.le_trans (le_snap bs T b hb h) h1⟩

theorem getD_mem_opts {β : Type} (o : Option β) (d : β) (l : List β) (h : d ∈ l) :
    o.getD d ∈ opts o l := by
  cases o <;> simp [opts, h]

theorem mem_opts_of_all {β : Type} [BEq β] [LawfulBEq β] (o : Option β) (l : List β) (v : β)
    (h : o.all (· == v) = true) (hl : v ∈ l) : v ∈ opts o l := by
  cases o <;> simp_all [opts]

theorem PVariation.mem_cands (p : PVariation) (y : VCase)
    (h1 : y.value ∈ opts p.value [0, p.big]) (h2 : y.construction ∈ opts p.construction bools)
    (h3 : y.urgent ∈ opts p.urgent bools) (h4 : y.funds ∈ opts p.funds bools)
    (h5 : y.earlierUp ∈ opts p.earlierUp (p.breaks.map (· - p.amount.getD 0)))
    (h6 : y.earlierDown ∈ opts p.earlierDown (p.breaks.map (· - p.amount.getD 0)))
    (h7 : y.amount ∈ opts p.amount
      (p.breaks.map (· - p.earlierUp.getD 0) ++ p.breaks.map (· - p.earlierDown.getD 0)))
    (h8 : y.up ∈ opts p.up bools) : y ∈ p.cands := by
  simp only [PVariation.cands, List.mem_flatMap, List.mem_map]
  exact ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, rfl⟩

theorem PVariation.breaks_mem (p : PVariation) :
    0 ∈ p.breaks ∧ 1 ∈ p.breaks ∧ ministerAbove + 1 ∈ p.breaks ∧
    ∀ v, p.value = some v → variationBandPct * v / 100 + 1 ∈ p.breaks := by
  refine ⟨by simp [PVariation.breaks], by simp [PVariation.breaks], by simp [PVariation.breaks], ?_⟩
  intro v hv; simp [PVariation.breaks, hv]

theorem PVariation.breaks_le (p : PVariation) (h : p.value = none) :
    ∀ b ∈ p.breaks, b ≤ ministerAbove + 1 := by
  simp [PVariation.breaks, h]

/-- The answer, read off the running total in the order's direction. -/
theorem run_eq (x : VCase) : x.run =
    if x.up then
      if 100 * (x.earlierUp + x.amount) ≤ variationBandPct * x.value then
        some (if ministerAbove < x.earlierUp + x.amount then [.head, .minister] else [.head])
      else if x.construction && x.urgent && x.funds then some [.head, .minister, .contractor]
      else none
    else if 100 * (x.earlierDown + x.amount) ≤ variationBandPct * x.value then some [.head]
    else some [.govBody, .contractor] := by
  cases h : x.up <;>
    simp [VCase.run, approvals, upTotal, downTotal, Contract.within, h]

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
  obtain ⟨_, b1, bM, bv⟩ := p.breaks_mem
  have hs := snap_le p.breaks (e + a)
  have hT := split_bounds eo p.amount e a _ he ha hs
  have hle := fun B (hB : snap p.breaks (e + a) ≤ B) => split_le eo p.amount _ B hB
  have hnone : p.value = none → snap p.breaks (e + a) ≤ ministerAbove + 1 :=
    fun h => snap_le_of _ _ _ (p.breaks_le h)
  generalize eo.getD (snap p.breaks (e + a) - p.amount.getD 0) +
    p.amount.getD (if eo.isNone then 0 else snap p.breaks (e + a) - eo.getD 0) = T' at hT hle ⊢
  have st := fun b hb => stretch p.breaks (e + a) T' b hT.1 hT.2 hb
  have hM := st _ bM
  have h1 := st _ b1
  refine ⟨?_, by omega⟩
  rw [variationBandPct_eq]
  cases hpv : p.value with
  | some v0 =>
    have : v0 = v := by simpa [hpv] using hv
    subst this
    have hb := st _ (bv _ hpv)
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
  obtain ⟨b0, _, _, _⟩ := p.breaks_mem
  have z : ∀ k, 0 ∈ p.breaks.map (· - k) := fun k => List.mem_map.mpr ⟨0, b0, Nat.zero_sub k⟩
  have sm : ∀ T k, snap p.breaks T - k ∈ p.breaks.map (· - k) :=
    fun T k => List.mem_map.mpr ⟨_, snap_mem _ T b0, rfl⟩
  have hbU : 100 * (p.earlierUp.getD (ministerAbove + 1) + p.amount.getD (ministerAbove + 1)) ≤ p.big := by
    simp only [PVariation.big]; omega
  have hbD : 100 * (p.earlierDown.getD (ministerAbove + 1) + p.amount.getD (ministerAbove + 1)) ≤ p.big := by
    simp only [PVariation.big]; omega
  cases up
  · have key := snap_total p p.earlierDown ed a v hed ha hv hbD
    simp only [PVariation.snapCase, Bool.false_eq_true, ↓reduceIte]
    refine ⟨p.mem_cands _ ?_ (mem_opts_of_all _ _ _ hc (mem_bools _))
      (mem_opts_of_all _ _ _ hu (mem_bools _)) (mem_opts_of_all _ _ _ hf (mem_bools _))
      ?_ ?_ ?_ (mem_opts_of_all _ _ _ hup (mem_bools _)), ?_⟩
    · exact getD_mem_opts _ _ _ (by split <;> simp)
    · exact getD_mem_opts _ _ _ (z _)
    · exact getD_mem_opts _ _ _ (sm _ _)
    · exact getD_mem_opts _ _ _ (by split <;> simp_all)
    · rw [run_eq, run_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, key.1]
  · have key := snap_total p p.earlierUp eu a v heu ha hv hbU
    simp only [PVariation.snapCase, ↓reduceIte]
    refine ⟨p.mem_cands _ ?_ (mem_opts_of_all _ _ _ hc (mem_bools _))
      (mem_opts_of_all _ _ _ hu (mem_bools _)) (mem_opts_of_all _ _ _ hf (mem_bools _))
      ?_ ?_ ?_ (mem_opts_of_all _ _ _ hup (mem_bools _)), ?_⟩
    · exact getD_mem_opts _ _ _ (by split <;> simp)
    · exact getD_mem_opts _ _ _ (sm _ _)
    · exact getD_mem_opts _ _ _ (z _)
    · exact getD_mem_opts _ _ _ (by split <;> simp_all)
    · rw [run_eq, run_eq]
      simp only [↓reduceIte, key.1, key.2]

/-! ### The guarantees -/

/-- **Agreement.** With every fact stated, the answer is the total model's. All amounts, any
    history. -/
theorem variation_agrees (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) :
    variationAsk (PVariation.of k hs c) = .known (approvals k hs c) := by
  rw [approvals_totals]
  simp [variationAsk, judge, PVariation.of, PVariation.cands, opts, VCase.run]

/-- **Soundness: decline to guess.** If the front end answers `known a`, every completion
    gives `a`, whatever the missing facts are, with any amounts. -/
theorem variation_sound (p : PVariation) (a : Option (List Approver))
    (h : variationAsk p = .known a) (x : VCase) (hx : p.admits x = true) : x.run = a := by
  obtain ⟨hm, he⟩ := variation_cover p x hx
  rw [← he]; exact judge_known _ _ _ a h _ hm

/-- The same, stated on the model: any contract, any list of earlier orders, any order that
    keeps the stated facts gets the answer `a`. -/
theorem variation_sound_history (p : PVariation) (a : Option (List Approver))
    (h : variationAsk p = .known a) (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder)
    (hx : p.admits ⟨k.value, k.construction, k.urgent, k.funds, upTotal hs, downTotal hs,
      c.amount, c.up⟩ = true) : approvals k hs c = a := by
  rw [approvals_totals]; exact variation_sound p a h _ hx

/-! ### Relevance, over a finite domain -/

def variationExact (p : PVariation) : Bool :=
  exact VCase.run p.admits variationSameBut p.cands p.gaps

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

theorem variation_exact_domain : variationDomain.all variationExact = true := by
  decide +kernel

/-- **Relevance.** On every input of `variationDomain`, the facts an `unknown` answer names
    are exactly the missing facts it depends on (`exact_spec`). -/
theorem variation_relevant (p : PVariation) (hp : p ∈ variationDomain) :
    (∀ y ∈ p.cands, p.admits y = true) ∧
    ((variationAsk p).isKnown = false → (variationAsk p).missing ≠ []) ∧
    (∀ F ∈ (variationAsk p).missing, ∃ y ∈ p.cands, ∃ z,
      p.admits z = true ∧ variationSameBut F y z = true ∧ z.run ≠ y.run) ∧
    (∀ g ∈ p.gaps, g.1 ∉ (variationAsk p).missing → ∀ y ∈ p.cands, ∀ z ∈ g.2 y, z.run = y.run) :=
  exact_spec _ _ _ _ _ (List.all_eq_true.mp variation_exact_domain p hp)

end QP.Semantics.Partial
