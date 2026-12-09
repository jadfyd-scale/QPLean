import QPLean.Gen.Norms
import QPLean.Semantics.Partial

/-!
# QPLean.Semantics.Query: answers read from the norms' typed fields (PLAN #9)

The models in `Semantics/` read 24 norms by name. The other norms are data: their wording is
checked (`Gen/Checks.lean`), but no theorem reads what they record. Yet most of what a question
asks (who approves, on whose recommendation, within how long, above what sum) is already a typed
field of some norm. This file reads those fields directly, for any norm, with no model per
article.

**Every answer cites.** A `Read α` is either `found v c`, where `c : Cite` names the norm, its
article and the spans the value rests on (the norm's own spans, passed through unopened), or
`notRecorded id what`, when the norm's fields do not record it (no such period, a time with no
figure, no start event). Nothing is filled in by default. Where the answer also turns on a fact of
the case, the result is the three-valued `Answer` of `Semantics/Partial.lean`, `unknown` naming the
missing `Fact`; where no `Fact` constructor exists for it (elapsed time), `Read.needs` names it.

**What it reads.** Only `id`, `art`, `kind`, `actor`, `statement`, `span`, `conditions` (as spans)
and the typed parts of `steps` (kind, by, reasoned), `periods` (n, unit, bound, from) and
`amounts` (value, unit, bound, of), each with its span. Not edges, votes or the inside of a span.

**What it does not do.** It does not decide which norm governs a case: conditions are quoted
text, not predicates (PLAN #6, not pursued). The caller picks the norm, by id or by article, and
the layer reads it. `requires n q = found false …` means *this norm's* recorded chain has no such
act, not that the law requires none anywhere: pass every norm that governs the case.

Sections:
1. citations and results;
2. lookup (by id, by article);
3. actor, kind, conditions;
4. the chain of acts (steps, plus the actor's own power) and what it requires;
5. periods and amounts, and tests of a stated quantity against them;
6. whole-pack checks on the typed content, by `decide +kernel` over all 789 norms;
7. coverage: which norms have their typed content read by some theorem.
-/

namespace QP.Query
open QP
open QP.Semantics.Partial (Answer Fact)

/-! ## 1 · Citations and results -/

/-- Where a value comes from: the norm's id, its article (position in `Gen.articles`), and the
    spans of the norm it rests on. -/
structure Cite where
  norm : String
  art : Nat
  spans : List Span
  deriving Repr

def cite (n : Norm) (ss : List Span) : Cite := ⟨n.id, n.art, ss⟩

/-- A value read from a norm, with its citation. -/
structure Cited (α : Type) where
  val : α
  cite : Cite
  deriving Repr

/-- An answer read from a norm; or the norm does not record it; or it turns on facts of the case
    that are not given (named). -/
inductive Read (α : Type) where
  | found (val : α) (cite : Cite)
  | notRecorded (norm : String) (what : String)
  | needs (facts : List String)
  deriving Repr

def Read.val? {α : Type} : Read α → Option α
  | .found v _ => some v
  | _ => none

def Read.cite? {α : Type} : Read α → Option Cite
  | .found _ c => some c
  | _ => none

instance {α : Type} [Repr α] : ToString (Read α) where
  toString
    | .found v c => s!"found {reprStr v}  [{c.norm} · art {c.art} · spans {reprStr c.spans}]"
    | .notRecorded id what => s!"not recorded in {id}: {what}"
    | .needs fs => s!"needs {fs}"

/-! ## 2 · Lookup -/

def byId (ns : List Norm) (id : String) : Option Norm := ns.find? (·.id == id)

/-- The norms of an article, by its key (`"reg-81"`, `"law-17bis"`), read from their ids. -/
def ofArticle (ns : List Norm) (key : String) : List Norm :=
  ns.filter fun n => (key ++ ".").isPrefixOf n.id

/-- The norms of an article, by its position in `Gen.articles`. -/
def inArt (ns : List Norm) (art : Nat) : List Norm := ns.filter (·.art == art)

/-- Run a query on the norm with this id. -/
def ask {α : Type} (ns : List Norm) (id : String) (f : Norm → Read α) : Read α :=
  match byId ns id with
  | some n => f n
  | none => .notRecorded id "no norm has this id"

/-! ## 3 · Actor, kind, conditions -/

/-- Who the norm addresses or empowers, cited at its operative words. -/
def actorOf (n : Norm) : Read Actor := .found n.actor (cite n [n.span])

def kindOf (n : Norm) : Read Kind := .found n.kind (cite n [n.span])

/-- How many conditions the norm attaches, and how they combine, cited at each condition. -/
def conditionsOf (n : Norm) : Read (Nat × CondLogic) :=
  if n.conditions.isEmpty then .notRecorded n.id "the norm attaches no condition"
  else .found (n.conditions.length, n.logic) (cite n n.conditions)

/-- Is the actor one of Article 1's authorities? (`bidder`, `contractor`, `instrument` and
    `other` are not.) -/
def Actor.isAuthority : Actor → Bool
  | .head | .committee | .committeeChair | .committeeSecretary | .minister | .ministry
  | .department | .govBody | .competentDept | .requestingDept | .councilOfMinisters
  | .primeMinister => true
  | _ => false

/-- A contracting party: the bidder or the contractor. -/
def Actor.isParty (a : Actor) : Bool := a == .bidder || a == .contractor

def Actor.isOther : Actor → Bool
  | .other _ => true
  | _ => false

/-! ## 4 · The chain of acts -/

/-- One act a norm requires: a step (recommendation, approval, consent…), or the norm's actor
    exercising the norm itself (`holds .power`: the Head *may* vary the contract). -/
inductive Act where
  | step (k : StepKind)
  | holds (k : Kind)
  deriving DecidableEq, Repr

structure Link where
  act : Act
  by_ : Actor
  reasoned : Bool
  deriving DecidableEq, Repr

/-- An act that authorises the outcome: an approval, a decision, or holding the power. -/
def Act.authorises : Act → Bool
  | .step .approval | .step .decision | .holds .power => true
  | _ => false

/-- The norm's steps, in the order the norm records them, each cited at its words. -/
def stepLinks (n : Norm) : List (Cited Link) :=
  n.steps.map fun s => ⟨⟨.step s.kind, s.by_, s.reasoned⟩, cite n [s.span]⟩

/-- The whole chain: the steps, then the actor acting under the norm, cited at the operative
    words. -/
def chain (n : Norm) : List (Cited Link) :=
  stepLinks n ++ [⟨⟨.holds n.kind, n.actor, false⟩, cite n [n.span]⟩]

/-- The spans the chain rests on: the operative words and every step. -/
def chainSpans (n : Norm) : List Span := n.span :: n.steps.map (·.span)

/-- Who must approve or decide, or holds the power, each with the words that say so. -/
def approvers (n : Norm) : List (Cited Actor) :=
  ((chain n).filter (·.val.act.authorises)).map fun c => ⟨c.val.by_, c.cite⟩

/-- What a question asks for. -/
inductive Need where
  /-- a decision or approval of `a`, or `a` holding the power -/
  | authorises (a : Actor)
  /-- a step of kind `k` by `a`; with `reasoned`, only a reasoned one (مسببة) counts -/
  | step (k : StepKind) (a : Actor) (reasoned : Bool := false)
  deriving DecidableEq, Repr

def Need.metBy : Need → Link → Bool
  | .authorises a, l => l.by_ == a && l.act.authorises
  | .step k a r, l => l.by_ == a && l.act == .step k && (!r || l.reasoned)

/-- Does the norm require `q`? `found true` cites the act; `found false` cites the whole chain
    (the operative words and every step), the evidence that the norm records no such act. -/
def requires (n : Norm) (q : Need) : Read Bool :=
  match (chain n).find? (fun c => q.metBy c.val) with
  | some c => .found true c.cite
  | none => .found false (cite n (chainSpans n))

/-- Over several norms that govern one case: true if any of them requires `q`. -/
def requiresAny (ns : List Norm) (q : Need) : Read Bool :=
  match ns.findSome? (fun n => match requires n q with
                                | .found true c => some c
                                | _ => none) with
  | some c => .found true c
  | none => .found false ⟨",".intercalate (ns.map (·.id)), (ns.head?.map (·.art)).getD 0,
                          ns.flatMap chainSpans⟩

/-! ## 5 · Periods and amounts -/

/-- A period's typed content. `from_` is empty when the text names no start. -/
structure Deadline where
  n : Nat
  unit : TimeUnit
  bound : Bound
  from_ : String
  deriving DecidableEq, Repr

/-- An amount's typed content. -/
structure Figure where
  value : Nat
  unit : AmountUnit
  bound : Bound
  of_ : String
  deriving DecidableEq, Repr

def periodsOf (n : Norm) : List (Cited Deadline) :=
  n.periods.map fun p => ⟨⟨p.n, p.unit, p.bound, p.from_⟩, cite n [p.span]⟩

def amountsOf (n : Norm) : List (Cited Figure) :=
  n.amounts.map fun a => ⟨⟨a.value, a.unit, a.bound, a.of_⟩, cite n [a.span]⟩

/-- The `i`-th period, if the norm records one with a figure. -/
def period (n : Norm) (i : Nat := 0) : Read Deadline :=
  match n.periods[i]? with
  | none => .notRecorded n.id s!"no period #{i}"
  | some p =>
    if p.bound == .unstated then .notRecorded n.id "the text sets a time but gives no figure"
    else .found ⟨p.n, p.unit, p.bound, p.from_⟩ (cite n [p.span])

/-- Does the period record the event it runs from? `from_` is empty when the text names none
    (ENCODING). One norm (reg-17.4) instead writes "not stated; presumably …" there; that is
    read as no start too, and `noStart` below lists it. -/
def hasStart (p : Period) : Bool := !(p.from_.isEmpty || "not stated".isPrefixOf p.from_)

/-- The event the `i`-th period runs from. -/
def startOf (n : Norm) (i : Nat := 0) : Read String :=
  match n.periods[i]? with
  | none => .notRecorded n.id s!"no period #{i}"
  | some p =>
    if !hasStart p then .notRecorded n.id "the text names no start for this period"
    else .found p.from_ (cite n [p.span])

/-- The `i`-th amount, if the norm records one with a figure. -/
def amount (n : Norm) (i : Nat := 0) : Read Figure :=
  match n.amounts[i]? with
  | none => .notRecorded n.id s!"no amount #{i}"
  | some a =>
    if a.bound == .unstated then .notRecorded n.id "the text names a sum but gives no figure"
    else .found ⟨a.value, a.unit, a.bound, a.of_⟩ (cite n [a.span])

/-- Does `x` stand to `n` as the bound says? `none` for an unstated bound. -/
def Bound.test : Bound → Nat → Nat → Option Bool
  | .within, x, n | .atMost, x, n => some (decide (x ≤ n))
  | .atLeast, x, n => some (decide (n ≤ x))
  | .exactly, x, n => some (x == n)
  | .lessThan, x, n => some (decide (x < n))
  | .moreThan, x, n => some (decide (n < x))
  | .unstated, _, _ => none

/-- A quantity of the case: stated, or `unknown` naming the fact. -/
def stated (F : Fact) : Option Nat → Answer Nat
  | some v => .known v
  | none => .unknown [F]

/-- The sum of two quantities of the case; unknown if either is, naming what both miss. -/
def plus : Answer Nat → Answer Nat → Answer Nat
  | .known a, .known b => .known (a + b)
  | x, y => .unknown (x.missing ++ y.missing).eraseDups

/-- Does the quantity `x` meet the `i`-th amount of `n`? A percentage is taken of `base`; for a
    sum or a count, `base` is not read (and so never named as missing). `unknown` when a quantity
    the test reads is not stated; `notRecorded` when the norm has no such amount or no figure. -/
def meets (n : Norm) (i : Nat) (x : Answer Nat) (base : Answer Nat := .known 1) :
    Answer (Read Bool) :=
  match n.amounts[i]? with
  | none => .known (.notRecorded n.id s!"no amount #{i}")
  | some a =>
    let c := cite n [a.span]
    if a.bound == .unstated then .known (.notRecorded n.id "the text names a sum but gives no figure")
    else if a.unit == .percent then
      match x, base with
      | .known v, .known b =>
        match Bound.test a.bound (100 * v) (a.value * b) with
        | some r => .known (.found r c)
        | none => .known (.notRecorded n.id "no bound")
      | _, _ => .unknown (x.missing ++ base.missing).eraseDups
    else
      match x with
      | .known v =>
        match Bound.test a.bound v a.value with
        | some r => .known (.found r c)
        | none => .known (.notRecorded n.id "no bound")
      | .unknown ms => .unknown ms

/-- Time elapsed since a period's start, in the units the case states. -/
structure Elapsed where
  days : Option Nat := none
  workingDays : Option Nat := none
  deriving Repr

/-- How far past the `i`-th period of `n` an act falls, given the time elapsed since the period's
    start, counted in the period's own unit (days and working days are never converted). The
    period must be a limit (`within` or `atMost`) with a figure and a start. -/
def lateBy (n : Norm) (i : Nat) (e : Elapsed) : Read Nat :=
  match n.periods[i]? with
  | none => .notRecorded n.id s!"no period #{i}"
  | some p =>
    let c := cite n [p.span]
    if p.bound == .unstated then .notRecorded n.id "the text sets a time but gives no figure"
    else if !(p.bound == .within || p.bound == .atMost) then
      .notRecorded n.id s!"period #{i} is not a time limit ({reprStr p.bound})"
    else if !hasStart p then .notRecorded n.id "the text names no start for this period"
    else match p.unit with
      | .days =>
        match e.days with
        | some d => .found (d - p.n) c
        | none => .needs [s!"days elapsed since {p.from_}"]
      | .workingDays =>
        match e.workingDays with
        | some d => .found (d - p.n) c
        | none => .needs [s!"working days elapsed since {p.from_}"]
      | u => .notRecorded n.id s!"counting in {reprStr u} is not implemented"

/-! ### Every citation is the norm's own

Whatever the query, the spans it cites are spans of the norm it read. Proved for all norms, not
by evaluation. -/

theorem chain_cites_own (n : Norm) : ∀ c ∈ chain n, c.cite.norm = n.id ∧ ∀ s ∈ c.cite.spans, s ∈ n.spans := by
  intro c hc
  simp only [chain, stepLinks, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨st, hst, rfl⟩ | rfl
  · refine ⟨rfl, ?_⟩
    intro s hs
    simp only [cite, List.mem_singleton] at hs
    subst hs
    simp [Norm.spans]
    exact Or.inr (Or.inr (Or.inl ⟨st, hst, rfl⟩))
  · refine ⟨rfl, ?_⟩
    intro s hs
    simp only [cite, List.mem_singleton] at hs
    subst hs
    simp [Norm.spans]

theorem period_cites_own (n : Norm) (i : Nat) (v : Deadline) (c : Cite) :
    period n i = .found v c → c.norm = n.id ∧ ∀ s ∈ c.spans, s ∈ n.spans := by
  unfold period
  split
  · intro h; cases h
  · rename_i p hp
    split
    · intro h; cases h
    · intro h
      cases h
      refine ⟨rfl, ?_⟩
      intro s hs
      simp only [cite, List.mem_singleton] at hs
      subst hs
      have : p ∈ n.periods := List.mem_of_getElem? hp
      simp [Norm.spans]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, this, rfl⟩)))

theorem amount_cites_own (n : Norm) (i : Nat) (v : Figure) (c : Cite) :
    amount n i = .found v c → c.norm = n.id ∧ ∀ s ∈ c.spans, s ∈ n.spans := by
  unfold amount
  split
  · intro h; cases h
  · rename_i a ha
    split
    · intro h; cases h
    · intro h
      cases h
      refine ⟨rfl, ?_⟩
      intro s hs
      simp only [cite, List.mem_singleton] at hs
      subst hs
      have : a ∈ n.amounts := List.mem_of_getElem? ha
      simp [Norm.spans]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, this, rfl⟩))))

/-! ## 6 · Whole-pack checks on the typed content

`Gen/Checks.lean` checks that every norm quotes the law and that every modal word is accounted
for: the norms' *wording*. These check what the norms *say*, over all 789, against the rules of
`docs/ENCODING.md` and the meaning of the types. Each fault function returns the ids of the norms
at fault, and each theorem pins that list to its exact value, as `Gen/Checks.lean` does: an empty
list proves there is no fault; a non-empty one is a proved finding, listed in the docstring. -/

/-- Ids of the norms with an element `p` holds of. -/
def faults {β : Type} (ns : List Norm) (elems : Norm → List β) (p : β → Bool) : List String :=
  (ns.filter fun n => (elems n).any p).map (·.id)

def stepsOf (n : Norm) : List Step := n.steps

/-- Approvals and decisions by a body outside Article 1's closed list (`.other`). -/
def otherApprovers (ns : List Norm) : List String :=
  faults ns stepsOf fun s => (s.kind == .approval || s.kind == .decision) && Actor.isOther s.by_

/-- Approvals and decisions by a contracting party (ENCODING: a party *consents*; an authority
    *approves*), and consents by anyone but a contracting party. -/
def partyStepFaults (ns : List Norm) : List String :=
  faults ns stepsOf fun s =>
    ((s.kind == .approval || s.kind == .decision) && Actor.isParty s.by_) ||
    (s.kind == .consent && !Actor.isParty s.by_)

/-- Steps marked reasoned (مسببة) that are neither a recommendation nor a decision. -/
def reasonedFaults (ns : List Norm) : List String :=
  faults ns stepsOf fun s => s.reasoned && !(s.kind == .recommendation || s.kind == .decision)

/-- A proposal, request or recommendation listed after an approval or decision (ENCODING: "List
    the steps in the order they happen: recommendation first, approval last"). -/
def preparatory (k : StepKind) : Bool := k == .proposal || k == .request || k == .recommendation
def final (k : StepKind) : Bool := k == .approval || k == .decision

def outOfOrder : List Step → Bool
  | [] => false
  | s :: rest => (final s.kind && rest.any (preparatory ·.kind)) || outOfOrder rest

def orderFaults (ns : List Norm) : List String :=
  (ns.filter fun n => outOfOrder n.steps).map (·.id)

/-- Steps the provision itself is said to take (`instrument` acts through no one). -/
def instrumentStepFaults (ns : List Norm) : List String :=
  faults ns stepsOf fun s => s.by_ == .instrument

/-- A period whose figure and bound disagree (n = 0 exactly when the bound is unstated), or that
    has a figure but no unit. -/
def periodFaults (ns : List Norm) : List String :=
  faults ns (·.periods) fun p =>
    ((p.n == 0) != (p.bound == .unstated)) || (p.bound != .unstated && p.unit == .unstated)

/-- Periods with a figure whose start event is not recorded. ENCODING allows this when the text
    names no start; the list is for a reader to confirm, period by period. -/
def noStart (ns : List Norm) : List String :=
  faults ns (·.periods) fun p => p.bound != .unstated && !hasStart p

/-- An amount whose figure and bound disagree (value = 0 exactly when the bound is unstated), or
    that has a figure but no unit. -/
def amountFaults (ns : List Norm) : List String :=
  faults ns (·.amounts) fun a =>
    ((a.value == 0) != (a.bound == .unstated)) || (a.bound != .unstated && a.unit == .unstated)

/-- Percentages above 100. -/
def over100 (ns : List Norm) : List String :=
  faults ns (·.amounts) fun a => a.unit == .percent && decide (100 < a.value)

/-- ENCODING: `permission` is for a private party, `power` for an authority. Permissions held by
    an Article 1 authority, and powers held by a contracting party. -/
def kindActorFaults (ns : List Norm) : List String :=
  (ns.filter fun n => (n.kind == .permission && Actor.isAuthority n.actor) ||
                      (n.kind == .power && Actor.isParty n.actor)).map (·.id)

/-- A norm addressed to no one (`instrument`, the provision speaking for itself) must define or
    scope; it cannot command, permit or empower. -/
def instrumentKindFaults (ns : List Norm) : List String :=
  (ns.filter fun n => n.actor == .instrument && !(n.kind == .definition || n.kind == .scope)).map (·.id)

/-- Every norm in which `a` approves, decides or holds the power. -/
def authorisedBy (a : Actor) (ns : List Norm) : List String :=
  (ns.filter fun n => (approvers n).any (·.val == a)).map (·.id)

/-! ### The results, pinned -/

set_option maxRecDepth 100000

/-- **Approvals and decisions by a body outside Article 1's list** (finding, 6 norms). Each is
    a body the law names but does not define: law-37.2 the Supreme Judicial Council (chooses the
    Disputes Committee's chair); law-38.1 the Disputes Settlement Committee; lawiss-2.2 the Amir;
    reg-8.1 "concerned State authorities"; reg-68.5 the director of the Competent Department;
    reg-90.4 the Inspection and Valuation Committee. None is an Article 1 actor misfiled as
    `.other`. -/
theorem other_approvers : otherApprovers Gen.norms =
    ["law-37.2", "law-38.1", "lawiss-2.2", "reg-8.1", "reg-68.5", "reg-90.4"] := by decide +kernel

/-- **A contracting party never approves or decides; only a contracting party consents.** No
    approval or decision step is by the bidder or the contractor, and every consent step is. -/
theorem party_steps : partyStepFaults Gen.norms = [] := by decide +kernel

/-- **Only recommendations and decisions are reasoned** (مسببة). -/
theorem reasoned_steps : reasonedFaults Gen.norms = [] := by decide +kernel

/-- **Steps run preparatory-first** (finding, 1 norm): no proposal, request or recommendation is
    listed after an approval or decision, except law-37.2, whose two steps (the Supreme Judicial
    Council chooses the chair, the Minister nominates two members) are parallel, as its note
    says; a step list cannot say "in parallel". -/
theorem step_order : orderFaults Gen.norms = ["law-37.2"] := by decide +kernel

/-- **The provision itself never takes a step.** -/
theorem instrument_steps : instrumentStepFaults Gen.norms = [] := by decide +kernel

/-- **Every period's figure, bound and unit agree**: a period has a figure exactly when its bound
    is stated, and no period with a figure lacks a unit. -/
theorem period_figures : periodFaults Gen.norms = [] := by decide +kernel

/-- **Periods with a figure but no recorded start** (finding, 9 norms). For eight (law-10.2,
    reg-12.1, reg-12.2, reg-27.5, reg-41.4, reg-68.9, reg-89.1, reg-92.2) `from_` is empty and the
    norm's note says the text names no start, as ENCODING asks. The ninth, reg-17.4 (the Head
    must approve within 10 days), writes "not stated; presumably …" into `from_` instead of
    leaving it empty: a data fault to fix in `law/norms/reg-017.json`. -/
theorem period_starts : noStart Gen.norms =
    ["law-10.2", "reg-12.1", "reg-12.2", "reg-17.4", "reg-27.5", "reg-41.4", "reg-68.9",
     "reg-89.1", "reg-92.2"] := by decide +kernel

/-- **Every amount's figure, bound and unit agree**, as for periods. -/
theorem amount_figures : amountFaults Gen.norms = [] := by decide +kernel

/-- **Percentages above 100** (finding, 1 norm): reg-102.8, 200% of the classification fee:
    «ضعف قيمة الرسم», twice the fee, a doubling and not a share. Every other percentage is at
    most 100. -/
theorem percent_le_100 : over100 Gen.norms = ["reg-102.8"] := by decide +kernel

/-- **Permissions go to private parties, powers to authorities**: no Article 1 authority holds
    a `permission`, and neither the bidder nor the contractor holds a `power`. -/
theorem kind_actor : kindActorFaults Gen.norms = [] := by decide +kernel

/-- **A norm addressed to no one only defines or scopes.** -/
theorem instrument_kinds : instrumentKindFaults Gen.norms = [] := by decide +kernel

/-- **Every place the Minister of Finance approves, decides or holds a power**, read from the
    steps and actors of all 789 norms (19 norms). -/
theorem minister_acts : authorisedBy .minister Gen.norms =
    ["law-9.9", "law-24.6", "law-26.6", "law-28.2", "law-34.1", "law-36.2", "law-37.6",
     "reg-47.8", "reg-55.4", "reg-55.6", "reg-66.2", "reg-68.11", "reg-81.2", "reg-81.4",
     "reg-81.11", "reg-82.2", "reg-83.4", "reg-101.5", "reg-108bis.5"] := by decide +kernel

/-! ## 7 · Coverage -/

/-- The 24 norms the hand-written models and their checks read by name (`Semantics/Figures`,
    `Boundaries`, `Sweeps`): before this file, the only norms whose typed content any theorem
    read. -/
def readByName : List String :=
  ["law-13.1", "reg-108bis.1", "reg-18.1", "reg-18.2", "reg-18.4", "reg-18.5", "reg-19.2",
   "reg-21.1", "reg-21.6", "reg-22.1", "reg-22.3", "reg-22.4", "reg-26.1", "reg-26.3",
   "reg-78.1", "reg-78.2", "reg-78.3", "reg-80.3", "reg-80.4", "reg-81.1", "reg-81.10",
   "reg-81.2", "reg-81.4", "reg-81.5"]

/-- Norms that record a step, a period or an amount. Each such element is an input of a check in
    §6 that fails if that element alone is malformed: every step of `partyStepFaults`,
    `reasonedFaults` and `instrumentStepFaults`; every period of `periodFaults`; every amount of
    `amountFaults` and `over100`. -/
def withContent (ns : List Norm) : List String :=
  (ns.filter fun n => !n.steps.isEmpty || !n.periods.isEmpty || !n.amounts.isEmpty).map (·.id)

/-- Norms whose typed content some theorem reads: `withContent`, or read by name. -/
def contentRead (ns : List Norm) : List String :=
  withContent ns ++ (readByName.filter fun i => !(withContent ns).contains i)

/-- The 24 are norms of the pack. -/
theorem readByName_exist : readByName.all (fun i => (Gen.norms.map (·.id)).contains i) = true := by
  decide +kernel

/-- **Coverage: 270 norms** have typed content (a step, a period or an amount) read by a
    kernel-checked theorem, against 24 before: the 267 norms that record a step (141), a period
    (96) or an amount (67), plus three of the 24 that record none (law-13.1, reg-18.1,
    reg-81.10, read for their kind). The kind and actor of all 789 are also read, by
    `kind_actor` and `instrument_kinds`. -/
theorem coverage_count :
    (withContent Gen.norms).length = 267 ∧
    (readByName.filter fun i => !(withContent Gen.norms).contains i) =
      ["law-13.1", "reg-18.1", "reg-81.10"] ∧
    (contentRead Gen.norms).length = 270 := by
  decide +kernel

end QP.Query
