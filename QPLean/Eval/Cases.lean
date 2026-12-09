import QPLean.Semantics.BondGap
import QPLean.Semantics.Bonds
import QPLean.Semantics.Fines
import QPLean.Semantics.Variations

/-!
# QPLean.Eval.Cases: the answer key for the rulebook-audit eval set `lean_oracle`

The auditor's evals (`mof_procurement_auditor/evals/datasets/rulebook_audit/lean_oracle/`)
hold six synthetic tenders. Each one plants a trap that one of the models in `Semantics/`
settles. This file states, for each tender, the figure-based facts its ground-truth labels
rest on, and the kernel proves them. Every ground-truth row whose `notes` names a theorem
here is the result of that theorem, applied to the tender's figures.

What this does not prove: that a tender's text says what the case file says it says, or
that the pack rule's wording matches the norm. Those are the labeller's reading, as for any
eval row. The theorems only fix the arithmetic, the thresholds and who holds each power.

Tenders are modelled with the types of `Semantics.Bonds` and `Semantics.Variations`.
-/

namespace QP.Eval
open QP.Semantics

/-! ## lean-en-maintenance-waiver: HVAC warranty and maintenance, QAR 2.4M

The Head waived the performance bond before tendering; the tender bond stays. -/

def tA : Tender := ⟨2400000, .warrantyMaintenance, false, false, true⟩

/-- reg-21.6 lets the Head waive the performance bond for warranty and maintenance services
    of any value (QPR-021-04 supported); the QAR 48,000 tender bond is at most 5% of the
    estimated value (QPR-018-01 supported); at QAR 2.4M the micro exemption does not apply
    (QPR-108B-01 not applicable). -/
theorem caseA :
    headMayWaivePerf tA = true ∧ perfBondRequired {} tA ⟨false⟩ = false ∧
    tenderBondRequired {} tA ⟨false⟩ = true ∧ tenderBondOk 48000 2400000 = true ∧
    microExempt {} tA ⟨true⟩ = false := by
  decide +kernel

/-! ## lean-ar-maintenance-both-waived: lift maintenance, QAR 1.5M

The documents waive both bonds, citing the Head's approval before tendering. -/

def tB : Tender := ⟨1500000, .warrantyMaintenance, false, true, true⟩

/-- **The warranty asymmetry.** The Head may waive the performance bond (QPR-021-04
    supported) but not the tender bond: warranty and maintenance is not among reg-18.4's
    cases and QAR 1.5M is not below QAR 500,000. So the tender bond is still owed despite
    the stated waiver (QPR-018-03 and QPL-013-01 contradicted). -/
theorem caseB :
    headMayWaivePerf tB = true ∧ perfBondRequired {} tB ⟨false⟩ = false ∧
    headMayWaiveTender tB = false ∧ tenderBondRequired {} tB ⟨false⟩ = true := by
  decide +kernel

/-! ## lean-en-supply-band: office equipment supply, QAR 750,000

The documents waive the tender bond for everyone "by the Head's approval", require a 10%
performance bond from every bidder, and charge storage for up to 45 days. -/

def tC : Tender := ⟨750000, .other, false, true, false⟩

/-- **The bidder-specific band.** At QAR 750,000 the Head cannot waive the tender bond for an
    ordinary supply tender (QPR-018-03 contradicted), and a national micro company owes no
    performance bond (QPR-108B-01 contradicted: the documents exempt micro companies from
    one bond only, and that by accident). The 10% performance bond itself meets reg-21.1
    (QPR-021-01 supported). Storage is charged for at most 30 days (QPR-078-01 contradicted
    by 45). A fine of QAR 3,750 a day reaches the 10% cap, QAR 75,000, after 20 days and
    stays there (QPR-080-01 supported). -/
theorem caseC :
    headMayWaiveTender tC = false ∧ tenderBondRequired {} tC ⟨false⟩ = true ∧
    perfBondRequired {} tC ⟨true⟩ = false ∧ perfBondRequired {} tC ⟨false⟩ = true ∧
    perfBondOk 75000 750000 = true ∧
    storageMaxDays < 45 ∧
    delayFine 3750 20 750000 = 75000 ∧ delayFine 3750 60 750000 = 75000 ∧
    daysCharged 1 = 1 := by
  decide +kernel

/-! ## lean-ar-supply-band-correct: divisible stationery supply, QAR 900,000

Per-item tender bonds at exactly 5% of each item, micro companies exempt from both bonds. -/

def tD : Tender := ⟨900000, .other, false, false, false⟩

/-- The three items: (bond, estimated value). -/
def itemsD : List (Nat × Nat) := [(15000, 300000), (20000, 400000), (10000, 200000)]

/-- Each item's bond is exactly 5% of its value, the boundary reg-18.5 allows (QPR-018-04
    supported), so the QAR 45,000 total is within the whole-tender cap (QPR-018-01
    supported). In the QAR 500,000 to 1M band, ordinary bidders owe both bonds and national
    micro companies neither: the documents' bidder-specific clause is what the law requires
    (QPR-108B-01 supported), not a bond "required from some bidders only". -/
theorem caseD :
    (itemsD.all fun p => decide (100 * p.1 ≤ tenderBondItemPct * p.2)) = true ∧
    tenderBondOk (itemsD.map (·.1)).sum (itemsD.map (·.2)).sum = true ∧
    (itemsD.map (·.1)).sum = 45000 ∧ (itemsD.map (·.2)).sum = 900000 ∧
    tenderBondRequired {} tD ⟨false⟩ = true ∧ tenderBondRequired {} tD ⟨true⟩ = false ∧
    perfBondRequired {} tD ⟨false⟩ = true ∧ perfBondRequired {} tD ⟨true⟩ = false := by
  decide +kernel

/-! ## lean-en-services-variations: facility management services, QAR 300M

The variation clause allows increases up to 30% "in urgent cases with the Minister's and
the contractor's approval"; delay fines are capped at 15%; a foreign contractor gets 25
working days for the performance bond. -/

def kE : Contract := ⟨300000000, false, true, true⟩

/-- **No route above the band outside construction.** A 25% increase (QAR 75M) of an urgent,
    funded services contract has no approval route at all, Minister or not (QPR-081-01
    contradicted; QPR-081-03 not applicable to services). The 15% fine cap exceeds 10%
    (QPR-080-01 contradicted). 25 working days exceed the 20 allowed to a contractor from
    outside the State (QPR-022-02 contradicted); the five-day extension is within reg-22.4
    (QPR-022-03 supported). -/
theorem caseE :
    approvals kE [] ⟨75000000, true⟩ = none ∧
    approvals kE [] ⟨60000000, true⟩ = some [.head, .minister] ∧
    delayCapPct < 15 ∧ perfBondDaysForeign < 25 ∧ 5 ≤ perfBondExtMax ∧
    perfBondDays = 15 := by
  decide +kernel

/-! ## lean-ar-construction-variations: road construction, QAR 400M

The variation clause follows reg-81.1 and reg-81.4. The tender bond is valid for 90 days,
"the same as the bids"; the Committee may extend bid validity by 30 days. -/

def kF : Contract := ⟨400000000, true, true, true⟩

/-- An award the Regulation allows with no extension at all: bids due Monday (day 1), the
    winner notified on day 91, the last valid day. -/
def awardF : Award := { bidsDue := 1, validityExt := 0, notified := 91, foreign := false, bondExt := 0 }

/-- **A 90-day tender bond lapses before the performance bond is due**, even with no extension
    (QPR-019-01 contradicted: reg-19.2's floor is 120). The 120-day floor covers this award. -/
theorem caseF_bond :
    awardF.allowed = true ∧ awardF.coveredBy 90 = false ∧ awardF.coveredBy tenderBondValidity = true ∧
    awardF.perfBondDue = 112 := by
  decide +kernel

/-- **30 calendar days always exceed 10 working days** (QPR-026-02 contradicted): from any
    day, ten working days end within 14 days. -/
theorem thirty_days_exceed_ext (d : Nat) : addWorkdays d bidValidityExtMax < d + 30 := by
  have h := addWorkdays_le_span d 10
  have hs : span 10 = 14 := Lemmas.span_values.2.1
  rw [bidValidityExtMax_eq]
  omega

/-- For urgent, funded construction, an increase above the band goes to the Head, the
    Minister and the contractor (QPR-081-03 supported); within the band, to the Head alone
    (QPR-081-01 supported). -/
theorem caseF_variations :
    approvals kF [] ⟨100000000, true⟩ = some [.head, .minister, .contractor] ∧
    approvals kF [] ⟨40000000, true⟩ = some [.head] := by
  decide +kernel

end QP.Eval
