import QPLean.Semantics.Boundaries
import QPLean.Eval.Cases

/-!
# QPLean.Semantics.Sweeps: exhaustive checks over finite domains

The theorems in `Semantics/` prove chosen facts. These sweeps instead run every model over
every fact pattern in a finite domain, and state the exact result: the list of counterexamples
(`[]` if none), or, where a list would be long, its length and its shape. So a change to a
model, a figure or an edge shows up here.

Each domain is Bool facts × amounts at and around every boundary the model uses, so every
region between two boundaries has a point. Where a model is constant on a region, a sweep
checks that too (`bond_regions`), so a value inside a region stands for the whole region.

What is swept:

1. **Comparators.** Each model's comparator against the bound its norm states (`lessThan`,
   `atMost`, …), at and around the figure. And norm pairs whose bounds must split the line
   between them with no gap and no overlap (≤ 20% and > 20%).
2. **Bonds.** Monotone in the tender's value; the Head's tender-bond cases inside his
   performance-bond cases; a micro company never owes what an ordinary bidder does not;
   the model constant between boundaries; the eval cases equal to their region's answer.
3. **Exceptions in the graph.** Every exception the bonds model applies has an edge in the
   graph, and the overlaps between a duty and its exceptions are resolved by those edges,
   duty by duty. The graph's exceptions to every norm whose figure a model uses, less the
   ones the models apply, are pinned.
4. **Variations.** The model's answer against the rules read from the norms (figure, bound,
   actor and approval steps of reg-81.1, 81.2, 81.4, 81.5): no overlap, no gap except the
   one the law leaves; approvals monotone in the upward total and the contract value; the
   Minister sticks; the history counts only through its two totals.
5. **Bond timeline.** The latest performance-bond due date over every allowed award, for
   each choice of extensions.
-/

namespace QP.Semantics.Sweep
open QP QP.Gen QP.Semantics QP.Semantics.Boundary

/-! ## Reading a bound -/

/-- `x` against `limit`, as a norm's bound says. `within` reads as "at most". -/
def holds : Bound → Nat → Nat → Bool
  | .lessThan, x, l => decide (x < l)
  | .atMost, x, l => decide (x ≤ l)
  | .within, x, l => decide (x ≤ l)
  | .atLeast, x, l => decide (l ≤ x)
  | .moreThan, x, l => decide (l < x)
  | .exactly, x, l => decide (x = l)
  | .unstated, _, _ => false

/-- The bound of a norm's first amount. -/
def amountBound (n : Norm) : Bound := (n.amounts.head?.map (·.bound)).getD .unstated
/-- The bound of a norm's first period. -/
def periodBound (n : Norm) : Bound := (n.periods.head?.map (·.bound)).getD .unstated

/-- Points just below, at and just above a limit, and one well clear on each side. -/
def around (l : Nat) : List Nat := [0, l - 1, l, l + 1, 2 * l]

def bools : List Bool := [false, true]

/-! ## 1 · Comparators against the norms' bounds -/

/-- Each entry: a check name and the points where the model and the norm's bound disagree. -/
def comparatorFaults : List (String × List Nat) :=
  let r := fun (name : String) (pts : List Nat) (ok : Nat → Bool) => (name, pts.filter (!ok ·))
  [ r "reg-18.4 Head's tender-bond waiver" (around 500000) fun v =>
      headMayWaiveTender (plain v) == holds (amountBound n_reg_18_4) v (amountOf n_reg_18_4),
    r "reg-21.6 Head's performance-bond waiver" (around 500000) fun v =>
      headMayWaivePerf (plain v) == holds (amountBound n_reg_21_6) v (amountOf n_reg_21_6),
    r "reg-108bis.1 micro exemption" (around 1000000) fun v =>
      microExempt {} (plain v) ⟨true⟩ == holds (amountBound n_reg_108bis_1) v (amountOf n_reg_108bis_1),
    r "reg-18.2 tender bond on 1,000,000" (around 50000) fun b =>
      tenderBondOk b 1000000 == holds (amountBound n_reg_18_2) (100 * b) (amountOf n_reg_18_2 * 1000000),
    r "reg-18.2 tender bond on 999,999" (around 50000) fun b =>
      tenderBondOk b 999999 == holds (amountBound n_reg_18_2) (100 * b) (amountOf n_reg_18_2 * 999999),
    r "reg-21.1 performance bond on 1,000,000" (around 100000) fun b =>
      perfBondOk b 1000000 == holds (amountBound n_reg_21_1) (100 * b) (amountOf n_reg_21_1 * 1000000),
    r "reg-21.1 performance bond on 999,999" (around 100000) fun b =>
      perfBondOk b 999999 == holds (amountBound n_reg_21_1) (100 * b) (amountOf n_reg_21_1 * 999999),
    r "reg-81.1 band on 100M" (around 20000000) fun t =>
      (plainK 100000000).within t == holds (amountBound n_reg_81_1) (100 * t) (amountOf n_reg_81_1 * 100000000),
    r "reg-81.4 above the band on 100M" (around 20000000) fun t =>
      (!(plainK 100000000).within t) == holds (amountBound n_reg_81_4) (100 * t) (amountOf n_reg_81_4 * 100000000),
    r "reg-81.5 above the band on 250,000,005" (around 50000001) fun t =>
      (!(plainK 250000005).within t) == holds (amountBound n_reg_81_5) (100 * t) (amountOf n_reg_81_5 * 250000005),
    r "reg-81.2 Minister on 400M" (around 50000000 |>.filter (· ≤ 80000000)) fun t =>
      needsMinister (plainK 400000000) [] (up t) == holds (amountBound n_reg_81_2) t (amountOf n_reg_81_2),
    r "reg-26.3 validity extension" (around 10) fun e =>
      (aw 2 e 92 false 0).allowed == holds (periodBound n_reg_26_3) e (periodOf n_reg_26_3),
    r "reg-22.4 bond-period extension" (around 5) fun e =>
      (aw 2 0 92 false e).allowed == holds (periodBound n_reg_22_4) e (periodOf n_reg_22_4),
    r "reg-80.3 fine within its cap" (around 10) fun d =>
      holds (amountBound n_reg_80_3) (100 * delayFine 10000 d 1000000) (amountOf n_reg_80_3 * 1000000),
    r "reg-80.4 partial fine within its cap" (around 10) fun d =>
      holds (amountBound n_reg_80_4) (100 * partialDelayFine 10000 d 1000000) (amountOf n_reg_80_4 * 1000000),
    r "reg-78.2 storage within 1% × 30 days" (around 30) fun d =>
      holds (periodBound n_reg_78_2) (100 * storageCharge 1000000 d)
        (amountOf n_reg_78_2 * periodOf n_reg_78_2 * 1000000) ]

/-- **Every comparator agrees with its norm's bound**, at and around each figure. -/
theorem comparators : comparatorFaults.filter (·.2 ≠ []) = [] := by decide +kernel

/-- Norm pairs whose bounds must split the line at the same figure: exactly one holds at every
    point. The 20% band (¶1) against ¶2 and ¶3; the 15-day withdrawal (Reg 78 ¶1) against the
    sale power after it (¶2). -/
def splitFaults : List (String × List Nat) :=
  let s := fun (name : String) (a b : Norm) (fa fb : Norm → Bound) (la lb : Nat) =>
    (name, (around la).filter fun x => (holds (fa a) x la != holds (fb b) x lb) == false)
  [ s "reg-81.1 / reg-81.4" n_reg_81_1 n_reg_81_4 amountBound amountBound (amountOf n_reg_81_1) (amountOf n_reg_81_4),
    s "reg-81.1 / reg-81.5" n_reg_81_1 n_reg_81_5 amountBound amountBound (amountOf n_reg_81_1) (amountOf n_reg_81_5),
    s "reg-78.1 / reg-78.3" n_reg_78_1 n_reg_78_3 periodBound periodBound (periodOf n_reg_78_1) (periodOf n_reg_78_3) ]

/-- **No gap and no overlap** between the band and the rules above it, or between the
    withdrawal period and the sale power. -/
theorem splits : splitFaults.filter (·.2 ≠ []) = [] := by decide +kernel

/-- Norm pairs that state one threshold twice must agree on figure and bound: the tender bond's
    5% (whole and per item), the Head's 500,000 (tender and performance bond), the delay cap's
    10% (whole and late part). -/
theorem twins :
    n_reg_18_2.amounts.map Amount.fig = n_reg_18_5.amounts.map Amount.fig ∧
    n_reg_18_4.amounts.map Amount.fig = n_reg_21_6.amounts.map Amount.fig ∧
    n_reg_80_3.amounts.map Amount.fig = n_reg_80_4.amounts.map Amount.fig := by
  decide +kernel

/-! ## 2 · Bonds over every fact pattern -/

/-- Values at and around 500,000 and 1,000,000, and one above both. -/
def bondValues : List Nat := [0, 499999, 500000, 500001, 999999, 1000000, 1000001, 2400000]
def subjects : List Subject := [.consultancy, .technicalResearchMedia, .warrantyMaintenance, .other]

/-- The facts of a tender other than its value. -/
abbrev TFacts := Subject × Bool × Bool × Bool

def tfacts : List TFacts :=
  subjects.flatMap fun s => bools.flatMap fun c => bools.flatMap fun wt => bools.map fun wp => (s, c, wt, wp)

def mk (v : Nat) (f : TFacts) : Tender := ⟨v, f.1, f.2.1, f.2.2.1, f.2.2.2⟩

/-- A tender as plain data, so a list of counterexamples can be compared. -/
def tkey (t : Tender) : Nat × TFacts := (t.value, t.subject, t.competition, t.headWaivedTender, t.headWaivedPerf)

/-- 8 values × 4 subjects × 2³ flags = 256 tenders; with the two bidders, 512 patterns. -/
def tenders : List Tender := bondValues.flatMap fun v => tfacts.map (mk v)

theorem Lemmas.tenders_length : tenders.length = 256 := by decide +kernel

/-- Everything the bonds model says about one tender. -/
def bondAnswers (t : Tender) : List Bool :=
  [headMayWaiveTender t, headMayWaivePerf t, microExempt {} t ⟨true⟩,
   tenderBondRequired {} t ⟨false⟩, tenderBondRequired {} t ⟨true⟩,
   perfBondRequired {} t ⟨false⟩, perfBondRequired {} t ⟨true⟩]

/-- Pairs `v < w` of values where a larger value creates a waiver or an exemption the smaller
    one lacked, or removes a bond the smaller one owed. -/
def bondMonotoneFaults : List (Nat × Nat × TFacts) :=
  bondValues.flatMap fun v => (bondValues.filter (v < ·)).flatMap fun w => (tfacts.filter fun f =>
    let s := mk v f; let l := mk w f
    !((!headMayWaiveTender l || headMayWaiveTender s) && (!headMayWaivePerf l || headMayWaivePerf s) &&
      (!microExempt {} l ⟨true⟩ || microExempt {} s ⟨true⟩) &&
      (!tenderBondRequired {} s ⟨false⟩ || tenderBondRequired {} l ⟨false⟩) &&
      (!tenderBondRequired {} s ⟨true⟩ || tenderBondRequired {} l ⟨true⟩) &&
      (!perfBondRequired {} s ⟨false⟩ || perfBondRequired {} l ⟨false⟩) &&
      (!perfBondRequired {} s ⟨true⟩ || perfBondRequired {} l ⟨true⟩))).map fun f => (v, w, f)

/-- **A larger tender never gains a waiver or an exemption**, and never loses a bond
    (28 pairs of values × 32 fact patterns). -/
theorem bond_monotone : bondMonotoneFaults = [] := by decide +kernel

/-- **The Head's tender-bond cases lie inside his performance-bond cases** (Reg 18 ¶3 ⊂ Reg 21
    ¶5), and **a micro company never owes a bond an ordinary bidder does not**. -/
theorem bond_inclusions :
    (tenders.filter (fun t => headMayWaiveTender t && !headMayWaivePerf t)).map tkey = [] ∧
    (tenders.filter (fun t => tenderBondRequired {} t ⟨true⟩ && !tenderBondRequired {} t ⟨false⟩)).map tkey = [] ∧
    (tenders.filter (fun t => perfBondRequired {} t ⟨true⟩ && !perfBondRequired {} t ⟨false⟩)).map tkey = [] := by
  decide +kernel

/-- The regions between the bonds' boundaries, each with the domain's values in it. -/
def bondRegions : List (List Nat) := [[0, 499999], [500000, 500001, 999999], [1000000, 1000001, 2400000]]

/-- The region of a value, by its first point. -/
def regionRep (v : Nat) : Nat := if v < 500000 then 0 else if v < 1000000 then 500000 else 1000000

/-- **The model is constant on each region**: every value in a region gives the same answers,
    for every subject, flag and bidder. So a point of the domain stands for its region. -/
theorem bond_regions :
    (bondRegions.flatMap fun g => tfacts.filter fun f =>
      !(g.all fun v => bondAnswers (mk v f) == bondAnswers (mk (g.headD 0) f))) = [] := by
  decide +kernel

/-- **The eval cases agree with their region.** Each bonds case of `Eval.Cases` (tenders A to D,
    at 2.4M, 1.5M, 750,000 and 900,000) gets the same answers as its region's point. 1.5M,
    750,000 and 900,000 are not in the domain; the region stands for them. -/
theorem cases_in_regions :
    ([QP.Eval.tA, QP.Eval.tB, QP.Eval.tC, QP.Eval.tD].filter fun t =>
      bondAnswers t != bondAnswers { t with value := regionRep t.value }).map tkey = [] := by
  decide +kernel

/-! ## 3 · Exceptions in the graph against the models -/

/-- The position of a norm, by id. -/
def at_ (id : String) : Nat := (norms.findIdx? (·.id == id)).getD 0

/-- Every norm that prevails over `id` (an exception to it, or a provision overriding it), from
    the generated graph. The same query as `examples/Exemptions.lean`. -/
def exceptionsTo (id : String) : List String :=
  (precedence links).filterMap fun (lo, hi) =>
    if lo == at_ id then (norms[hi]?).map (·.id) else none

/-- The duties the bonds model relaxes, and every norm whose figure a model uses. -/
def watched : List String :=
  ["law-13.1", "reg-18.1", "law-13.2", "reg-21.2",
   "reg-18.2", "reg-18.4", "reg-18.5", "reg-19.2", "reg-21.1", "reg-21.6", "reg-22.1", "reg-22.3",
   "reg-22.4", "reg-26.1", "reg-26.3", "reg-108bis.1", "reg-78.2", "reg-80.3", "reg-80.4",
   "reg-81.1", "reg-81.2"]

/-- The graph's answer for each watched norm, as a literal. `graph_exceptions` proves it is
    what the graph says, so the sweeps below can use it without re-reading 789 norms. -/
def graphExceptions : List (String × List String) :=
  [("law-13.1", ["law-7.4", "law-8bis.1", "law-14.1"]),
   ("reg-18.1", ["reg-18.4", "reg-108bis.1"]),
   ("law-13.2", ["law-7.4", "law-14.1"]),
   ("reg-21.2", ["reg-21.3", "reg-21.4", "reg-21.6", "reg-108bis.1"]),
   ("reg-18.2", ["reg-18.5", "reg-27.8", "reg-54.5"]),
   ("reg-18.4", []), ("reg-18.5", []), ("reg-19.2", []),
   ("reg-21.1", ["reg-54.5"]),
   ("reg-21.6", []),
   ("reg-22.1", ["reg-69.1", "reg-22.3"]),
   ("reg-22.3", ["reg-69.1"]),
   ("reg-22.4", []),
   ("reg-26.1", ["reg-26.2"]),
   ("reg-26.3", []), ("reg-108bis.1", []), ("reg-78.2", []),
   ("reg-80.3", ["reg-80.4"]),
   ("reg-80.4", []),
   ("reg-81.1", ["reg-81.3", "reg-81.4", "reg-81.5", "reg-81.11"]),
   ("reg-81.2", [])]

/-- **The graph, pinned**: what prevails over each watched norm. -/
theorem graph_exceptions : watched.map (fun d => (d, exceptionsTo d)) = graphExceptions := by
  decide +kernel

def exceptionsOf (id : String) : List String := ((graphExceptions.find? (·.1 == id)).map (·.2)).getD []

/-- What each model applies as an exception to each watched norm. -/
def applied : List (String × List String) :=
  [("law-13.1", ["law-7.4"]), ("reg-18.1", ["reg-18.4", "reg-108bis.1"]),
   ("law-13.2", ["law-7.4"]), ("reg-21.2", ["reg-21.6", "reg-108bis.1"]),
   ("reg-18.2", ["reg-18.5"]), ("reg-22.1", ["reg-69.1", "reg-22.3"]), ("reg-22.3", ["reg-69.1"]),
   ("reg-80.3", ["reg-80.4"]), ("reg-81.1", ["reg-81.4", "reg-81.5"])]

def appliedTo (id : String) : List String := ((applied.find? (·.1 == id)).map (·.2)).getD []

/-- **Every exception a model applies is in the graph** against the norm it relaxes. -/
theorem applied_in_graph :
    applied.filter (fun (d, es) => !es.all (exceptionsTo d).contains) = [] := by decide +kernel

/-- **What the graph has and the models leave out.** law-8bis.1 (no tender bond in a practice or
    direct agreement) and law-14.1 (the Head's SME exemption on a Qatar Development Bank
    undertaking): the model has no method and no SME fields. reg-21.3, reg-21.4: other forms of
    the performance bond, not exemptions. reg-27.8: a technical-envelope-only tender fixes the
    tender bond from the feasibility study. reg-54.5: framework contracts compute both bonds on
    a fifth of the maximum value. The bond checks know neither. reg-26.2:
    shorter validity for exchange-traded goods; it only brings the award earlier. reg-81.3:
    variation during the maintenance period; reg-81.11: change orders the Department lets bodies
    make without the Committee. -/
theorem not_applied :
    (watched.map fun d => (d, exceptionsTo d)).filterMap (fun (d, es) =>
      match es.filter (!(appliedTo d).contains ·) with
      | [] => none
      | l => some (d, l)) =
    [("law-13.1", ["law-8bis.1", "law-14.1"]), ("law-13.2", ["law-14.1"]),
     ("reg-21.2", ["reg-21.3", "reg-21.4"]), ("reg-18.2", ["reg-27.8", "reg-54.5"]), ("reg-21.1", ["reg-54.5"]),
     ("reg-26.1", ["reg-26.2"]), ("reg-81.1", ["reg-81.3", "reg-81.11"])] := by
  decide +kernel

/-! ### Overlaps between a duty and its exceptions

A bidder in a competition, or a micro company under QAR 1M, falls under a duty (lodge the bond)
and an exception (it need not). That is an overlap the law intends, and the graph says which
prevails. The duty is stated twice, though: law-13.1 and reg-18.1 for the tender bond; law-13.2
and reg-21.2 for the performance bond. Each exception's edge points at one of the two. -/

/-- The exceptions that fire for a pattern and that the model applies to the tender bond. -/
def tenderFiring (t : Tender) (b : Bidder) : List String :=
  (if t.competition then ["law-7.4"] else []) ++
  (if t.headWaivedTender && headMayWaiveTender t then ["reg-18.4"] else []) ++
  (if microExempt {} t b then ["reg-108bis.1"] else [])

/-- The same for the performance bond. -/
def perfFiring (t : Tender) (b : Bidder) : List String :=
  (if t.competition then ["law-7.4"] else []) ++
  (if t.headWaivedPerf && headMayWaivePerf t then ["reg-21.6"] else []) ++
  (if microExempt {} t b then ["reg-108bis.1"] else [])

def patterns : List (Tender × Bidder) := tenders.flatMap fun t => [(t, ⟨false⟩), (t, ⟨true⟩)]

/-- **The model's answer is the graph's precedence**: the bond is owed exactly when no
    exception fires, and every exception that fires prevails, in the graph, over one of the
    two statements of the duty. -/
theorem bonds_follow_precedence :
    (patterns.filter (fun (t, b) =>
      tenderBondRequired {} t b != (tenderFiring t b).isEmpty ||
      !(tenderFiring t b).all (fun e => (exceptionsOf "law-13.1").contains e || (exceptionsOf "reg-18.1").contains e) ||
      perfBondRequired {} t b != (perfFiring t b).isEmpty ||
      !(perfFiring t b).all (fun e => (exceptionsOf "law-13.2").contains e || (exceptionsOf "reg-21.2").contains e))).map
      (fun (t, b) => (tkey t, b.nationalMicro)) = [] := by
  decide +kernel

/-- **But each overlap is resolved against one statement of the duty only.** For each pattern
    the model exempts, and each statement of the duty, the exceptions that fire with no edge
    over that statement. Collected over the 512 patterns: law-7.4 (competition) has edges
    only to the Law's duties, so nothing in the graph lifts reg-18.1 or reg-21.2 in a
    competition; reg-18.4, reg-21.6 and reg-108bis.1 have edges only to the Regulation's, so
    nothing lifts law-13.1 or law-13.2 for them. No edge links law-13.1 to reg-18.1, or law-13.2
    to reg-21.2. -/
theorem duty_twins_unlinked :
    (patterns.flatMap (fun (t, b) =>
      (["law-13.1", "reg-18.1"].flatMap fun d => (tenderFiring t b).filterMap fun e =>
        if (exceptionsOf d).contains e then none else some (d, e)) ++
      (["law-13.2", "reg-21.2"].flatMap fun d => (perfFiring t b).filterMap fun e =>
        if (exceptionsOf d).contains e then none else some (d, e)))).eraseDups =
    [("law-13.1", "reg-108bis.1"), ("law-13.2", "reg-108bis.1"), ("law-13.2", "reg-21.6"),
     ("law-13.1", "reg-18.4"), ("reg-18.1", "law-7.4"), ("reg-21.2", "law-7.4")] := by
  decide +kernel

/-- Law 13 ¶1 and Reg 18 ¶1 state the same duty, the same way: a duty on the bidder, with no
    condition and no edge. -/
theorem tender_duty_twins :
    n_law_13_1.kind = n_reg_18_1.kind ∧ n_law_13_1.actor = n_reg_18_1.actor ∧
    n_law_13_1.conditions = [] ∧ n_reg_18_1.conditions = [] ∧
    n_law_13_1.edges.length = 0 ∧ n_reg_18_1.edges.length = 0 ∧
    (n_law_13_1.links links).length = 0 ∧ (n_reg_18_1.links links).length = 0 := by
  decide +kernel

/-! ## 4 · Variations over every fact pattern -/

/-- Contract values: 100M (band 20M), 250M (band exactly 50M), 250,000,005 (the least value
    where the band passes 50M) and 400M (band 80M). -/
def kValues : List Nat := [100000000, 250000000, 250000005, 400000000]

/-- 4 values × 2³ flags (construction, urgent, funds). -/
def contracts : List Contract :=
  kValues.flatMap fun v => bools.flatMap fun c => bools.flatMap fun u => bools.map fun f => ⟨v, c, u, f⟩

/-- Amounts at and around every boundary: 20M, 50M, 80M, and the 250,000,005 edge (50,000,001). -/
def amounts : List Nat :=
  [0, 1, 20000000, 20000001, 50000000, 50000001, 80000000, 80000001, 100000000]

def orders : List ChangeOrder := amounts.flatMap fun a => [up a, down a]

/-- No earlier order, or one. -/
def histories : List (List ChangeOrder) := [] :: orders.map ([·])

/-- 32 contracts × 19 histories × 18 orders = 10,944 patterns. -/
def vpatterns : List (Contract × List ChangeOrder × ChangeOrder) :=
  contracts.flatMap fun k => histories.flatMap fun hs => orders.map fun c => (k, hs, c)

/-- A pattern as plain data. -/
def okey (c : ChangeOrder) : Nat × Bool := (c.amount, c.up)

def vkey (p : Contract × List ChangeOrder × ChangeOrder) : (Nat × Bool × Bool × Bool) × List (Nat × Bool) × Nat × Bool :=
  ((p.1.value, p.1.construction, p.1.urgent, p.1.funds), p.2.1.map okey, okey p.2.2)

theorem Lemmas.vpatterns_length : vpatterns.length = 10944 := by decide +kernel

/-- The total that counts for an order: upward or downward, each on its own (reg-81.9). -/
def dirTotal (hs : List ChangeOrder) (c : ChangeOrder) : Nat :=
  if c.up then upTotal (hs ++ [c]) else downTotal (hs ++ [c])

/-- A rule's figure and bound, applied as a percentage of the contract value. -/
def pctTest (n : Norm) (k : Contract) (t : Nat) : Bool :=
  holds (amountBound n) (100 * t) (amountOf n * k.value)

/-- The rules of Art. 81, read from their norms' figures and bounds, not from the model.
    reg-81.1: within the band, either way. reg-81.4: upward above it, urgent funded
    construction. reg-81.5: downward above it. -/
def fires (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) : List String :=
  let t := dirTotal hs c
  (if pctTest n_reg_81_1 k t then ["reg-81.1"] else []) ++
  (if c.up && pctTest n_reg_81_4 k t && k.construction && k.urgent && k.funds then ["reg-81.4"] else []) ++
  (if !c.up && pctTest n_reg_81_5 k t then ["reg-81.5"] else [])

/-- reg-81.2 (¶1): the upward total over its figure, by its bound. -/
def fires81_2 (hs : List ChangeOrder) (c : ChangeOrder) : Bool :=
  c.up && holds (amountBound n_reg_81_2) (upTotal (hs ++ [c])) (amountOf n_reg_81_2)

def Approver.actor : Approver → Actor
  | .head => .head | .minister => .minister | .contractor => .contractor | .govBody => .govBody

/-- Who a norm makes approve: its actor, and whoever its steps say approves, consents or
    decides. Recommendations do not count. -/
def approversOf (n : Norm) : List Actor :=
  n.actor :: (n.steps.filter (fun s => s.kind == .approval || s.kind == .consent || s.kind == .decision)).map (·.by_)

/-- The approvers the rules give, read from the norms. -/
def ruleApprovers (k : Contract) (hs : List ChangeOrder) (c : ChangeOrder) : Option (List Actor) :=
  match fires k hs c with
  | ["reg-81.1"] => some (approversOf n_reg_81_1 ++ if fires81_2 hs c then approversOf n_reg_81_2 else [])
  | ["reg-81.4"] => some (approversOf n_reg_81_4)
  | ["reg-81.5"] => some (approversOf n_reg_81_5)
  | _ => none

def sameSet (a b : List Actor) : Bool := a.all b.contains && b.all a.contains

/-- **No overlap**: no pattern where two of reg-81.1, 81.4, 81.5 fire. -/
theorem variations_no_overlap : (vpatterns.filter (fun (k, hs, c) => (fires k hs c).length > 1)).map vkey = [] := by
  decide +kernel

/-- **The model gives the rules' approvers**, as sets, in every pattern, and `none` exactly where
    no rule fires. -/
theorem variations_follow_rules :
    (vpatterns.filter (fun (k, hs, c) =>
      match approvals k hs c, ruleApprovers k hs c with
      | some a, some r => !sameSet (a.map Approver.actor) r
      | none, none => false
      | _, _ => true)).map vkey = [] := by
  decide +kernel

/-- **The gap is the one the law leaves.** The patterns with no route are exactly the upward
    orders above the band on a contract that is not urgent, funded construction: 2,758 of the
    10,944. -/
theorem variations_gap :
    (vpatterns.filter (fun (k, hs, c) => (approvals k hs c).isNone)).length = 2758 ∧
    (vpatterns.filter (fun (k, hs, c) => (approvals k hs c).isNone !=
      (c.up && !k.within (upTotal (hs ++ [c])) && !(k.construction && k.urgent && k.funds)))).map vkey = [] := by
  decide +kernel

/-- **Funds under ¶1.** «أن تتوافر الاعتمادات المالية اللازمة» (¶1.2) is one of the controls «وذلك
    كله وفقاً للضوابط التالية» puts on every ¶1 variation, yet the model gives ¶1 its route
    without funds; only the ¶2 route checks them. 2,320 patterns have no funds and still a
    ¶1 route, up or down. A finding, not a fix: the model states the choice. -/
theorem variations_without_funds :
    (vpatterns.filter (fun (k, hs, c) => !k.funds && (fires k hs c).contains "reg-81.1" &&
      (approvals k hs c).isSome)).length = 2320 := by
  decide +kernel

/-- **The eval cases agree with the rules.** Cases E and F of `Eval.Cases` (a QAR 300M services
    contract, a QAR 400M road contract) use values and amounts outside the swept ones. For
    each of their orders, the rules read from the norms give the model's approvers. -/
theorem cases_follow_rules :
    ([(QP.Eval.kE, ([] : List ChangeOrder), up 75000000), (QP.Eval.kE, [], up 60000000),
      (QP.Eval.kF, [], up 100000000), (QP.Eval.kF, [], up 40000000)].filter fun (k, hs, c) =>
      match approvals k hs c, ruleApprovers k hs c with
      | some a, some r => !sameSet (a.map Approver.actor) r
      | none, none => false
      | _, _ => true).map vkey = [] := by
  decide +kernel

/-! ### Monotone where the law implies it -/

/-- Approvers as a partial order: `none` (no route) is the top; otherwise more approvers is
    higher. -/
def weaker : Option (List Approver) → Option (List Approver) → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => a.all b.contains

/-- Pairs `a < b` of upward amounts where the larger one drops an approver, or has a route
    the smaller one lacked. -/
def upMonotoneFaults : List (Contract × Nat × Nat) :=
  contracts.flatMap fun k => amounts.flatMap fun a => (amounts.filter (a < ·)).filterMap fun b =>
    if weaker (approvals k [] (up a)) (approvals k [] (up b)) then none else some (k, a, b)

/-- **A larger upward total never removes an approval**, and never opens a route the smaller one
    lacked (36 pairs × 32 contracts). -/
theorem up_monotone : upMonotoneFaults.map (fun (k, a, b) => (k.value, a, b)) = [] := by decide +kernel

/-- **A larger contract never adds an approval to an increase** (6 pairs of values × 8 flags ×
    9 amounts). -/
theorem up_monotone_value :
    (kValues.flatMap fun v => (kValues.filter (v < ·)).flatMap fun w =>
      bools.flatMap fun c => bools.flatMap fun u => bools.flatMap fun f => amounts.filter fun a =>
        !weaker (approvals ⟨w, c, u, f⟩ [] (up a)) (approvals ⟨v, c, u, f⟩ [] (up a))) = [] := by
  decide +kernel

/-- **Decreases are not monotone in that sense, by the Arabic.** A larger cut moves the decision
    from the Head (¶1) to the Government Body (¶3): «يجوز للجهة الحكومية ... بالتخفيض بنسبة تزيد
    على (20)». So the Head drops out. Every failing pair is that switch:
    a cut within the band against one above it, 70 such pairs over the four values, × 8 flags
    = 560. -/
theorem down_not_monotone :
    let fs := contracts.flatMap fun k => amounts.flatMap fun a => (amounts.filter (a < ·)).filterMap fun b =>
      if weaker (approvals k [] (down a)) (approvals k [] (down b)) then none
      else some (approvals k [] (down a), approvals k [] (down b))
    fs.length = 560 ∧ fs.eraseDups = [(some [.head], some [.govBody, .contractor])] := by
  decide +kernel

/-! ### The Minister sticks, and the history counts only through its totals -/

/-- Amounts for earlier orders: small, 30M, exactly 50M, just over 50M. -/
def amounts2 : List Nat := [1, 30000000, 50000000, 50000001]
def orders2 : List ChangeOrder := amounts2.flatMap fun a => [up a, down a]

/-- No earlier order, one or two: 1 + 8 + 64 = 73 histories. -/
def histories2 : List (List ChangeOrder) :=
  [] :: (orders2.map ([·]) ++ orders2.flatMap fun a => orders2.map fun b => [a, b])

/-- Contracts on either side of 250M, every flag. -/
def contracts2 : List Contract := contracts.filter fun k => k.value == 100000000 || k.value == 400000000

/-- **Once the upward total passes QAR 50M, every later increase needs the Minister**, or has no
    route: `minister_sticks` over 73 histories × 9 increases × 16 contracts. -/
theorem minister_sticks_swept :
    (contracts2.flatMap fun k => histories2.flatMap fun hs => amounts.filter fun a =>
      decide (upTotal hs > ministerAbove) && (approvals k hs (up a)).isSome &&
        !needsMinister k hs (up a)) = [] := by
  decide +kernel

/-- **Only the two totals count** (reg-81.9, reg-81.10): any history gives the same answer as
    one upward and one downward order of its totals, and as the same orders reversed. Over 73
    histories × 18 orders × 16 contracts. -/
theorem history_only_totals :
    (contracts2.flatMap fun k => histories2.flatMap fun hs => orders.filter fun c =>
      approvals k hs c != approvals k [up (upTotal hs), down (downTotal hs)] c ||
      approvals k hs c != approvals k hs.reverse c).map okey = [] := by
  decide +kernel

/-! ## 5 · The bond timeline: the latest due date for each choice of extensions -/

/-- The latest performance-bond due date, in days after the bid deadline, over every allowed
    award: bids due on any day of the week, notified on any allowed day. -/
def latestDue (ext : Nat) (foreign : Bool) (bx : Nat) : Nat :=
  (List.range 7).foldl (fun m due =>
    (List.range (addWorkdays (due + bidValidity) ext + 1)).foldl (fun m n =>
      let a : Award := ⟨due, ext, n, foreign, bx⟩
      if a.allowed then max m (a.perfBondDue - due) else m) m) 0

/-- **Where the 120-day floor fails.** With no extension the bond is due by day 111 (domestic)
    or 118 (foreign); the 5-day bond extension adds 7; the 10-day validity extension adds 14.
    Above 120 days: the foreign winner given the bond extension (125), and any award after
    the validity extension (125 to 139). The week repeats (`Lemmas.addWorkdays_add7`), so seven
    deadlines cover every date. -/
theorem latest_due_table :
    [(0, false, 0), (0, false, 5), (0, true, 0), (0, true, 5),
     (10, false, 0), (10, false, 5), (10, true, 0), (10, true, 5)].map
      (fun (e, f, b) => latestDue e f b) =
    [111, 118, 118, 125, 125, 132, 132, 139] := by
  decide +kernel

end QP.Semantics.Sweep
