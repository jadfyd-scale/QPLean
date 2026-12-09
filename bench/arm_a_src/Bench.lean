import QPLean
open QP QP.Gen QP.Semantics

def at_ (id : String) : Nat := (norms.findIdx? (·.id == id)).getD 0
def exceptionsTo (id : String) : List String :=
  (precedence norms).filterMap fun (lo, hi) =>
    if lo == at_ id then (norms[hi]?).map (·.id) else none

-- graph: exceptions to the bond duties
#eval ("law-13.1", exceptionsTo "law-13.1")
#eval ("law-13.2", exceptionsTo "law-13.2")
#eval ("reg-18.1", exceptionsTo "reg-18.1")
#eval ("reg-21.1", exceptionsTo "reg-21.1")
#eval ("reg-21.2", exceptionsTo "reg-21.2")

-- q01: max tender bond on 3,400,000
#eval ((List.range 200001).filter (fun b => tenderBondOk b 3400000)).getLast?
#eval (tenderBondOk 170000 3400000, tenderBondOk 170001 3400000)
-- q02: min perf bond on contract value 3,250,000
#eval ((List.range 400000).find? (fun b => perfBondOk b 3250000))
#eval (perfBondOk 325000 3250000, perfBondOk 324999 3250000)
-- q03: office furniture supply, exactly 500,000
#eval headMayWaiveTender ⟨500000, .other, false, false, false⟩
#eval tenderBondRequired {} ⟨500000, .other, false, true, false⟩ ⟨false⟩
-- q04: cleaning services 420,000 (value condition only)
#eval headMayWaiveTender ⟨420000, .other, false, false, false⟩
-- q05: consultancy
#eval headMayWaiveTender ⟨0, .consultancy, false, false, false⟩
-- q06: maintenance, 2,000,000, no waiver (method not modelled)
#eval (tenderBondRequired {} ⟨2000000, .warrantyMaintenance, false, false, false⟩ ⟨false⟩,
       perfBondRequired {} ⟨2000000, .warrantyMaintenance, false, false, false⟩ ⟨false⟩)
-- q07: competition
#eval (tenderBondRequired {} ⟨0, .other, true, false, false⟩ ⟨false⟩, perfBondRequired {} ⟨0, .other, true, false, false⟩ ⟨false⟩)
#eval (tenderBondRequired {} ⟨0, .other, true, false, false⟩ ⟨true⟩, perfBondRequired {} ⟨0, .other, true, false, false⟩ ⟨true⟩)
-- q08: spare parts supply 1.5M, no waiver; any bidder
#eval (perfBondRequired {} ⟨1500000, .other, false, false, false⟩ ⟨false⟩, perfBondRequired {} ⟨1500000, .other, false, false, false⟩ ⟨true⟩)
-- q09: national micro, exactly 1,000,000, no waiver, any subject
#eval [Subject.consultancy, .technicalResearchMedia, .warrantyMaintenance, .other].map fun s =>
  (tenderBondRequired {} ⟨1000000, s, false, false, false⟩ ⟨true⟩, perfBondRequired {} ⟨1000000, s, false, false, false⟩ ⟨true⟩)
-- q10: micro (nationality unknown), 700,000 stationery, no waiver
#eval (tenderBondRequired {} ⟨700000, .other, false, false, false⟩ ⟨true⟩, tenderBondRequired {} ⟨700000, .other, false, false, false⟩ ⟨false⟩)
-- q11: 12M supply, perf waiver
#eval headMayWaivePerf ⟨12000000, .other, false, false, false⟩

-- q13: default validity, bond at 120 days, max validity extension; every weekday of bid deadline
#eval (List.range 7).map fun d =>
  let a : Award := { bidsDue := d, validityExt := bidValidityExtMax, notified := d, foreign := false, bondExt := 0 }
  (d, a.validityEnd, d + tenderBondValidity, decide (a.validityEnd ≤ d + tenderBondValidity))
-- q14: 90-day validity, 75 elapsed
#eval (bidValidity, bidValidity - 75)
#eval let a : Award := { bidsDue := 0, validityExt := 0, notified := 0, foreign := false, bondExt := 0 }
      a.validityEnd - 75
-- q15: foreign, max extension
#eval ({ bidsDue := 0, validityExt := 0, notified := 0, foreign := true, bondExt := perfBondExtMax } : Award).bondPeriod
#eval ({ bidsDue := 0, validityExt := 0, notified := 0, foreign := true, bondExt := perfBondExtMax } : Award).allowed

-- q17
#eval approvals ⟨250000000, false, false, true⟩ [⟨30000000, true⟩] ⟨20000000, true⟩
-- q18
#eval approvals ⟨400000000, false, false, true⟩ [⟨45000000, true⟩] ⟨15000000, true⟩
-- q19
#eval approvals ⟨100000000, false, false, true⟩ [⟨8000000, false⟩, ⟨12000000, true⟩] ⟨10000000, true⟩
-- q20
#eval approvals ⟨40000000, false, true, true⟩ [] ⟨12000000, true⟩
-- q21: urgency unknown
#eval (approvals ⟨80000000, true, true, true⟩ [] ⟨20000000, true⟩, approvals ⟨80000000, true, false, true⟩ [] ⟨20000000, true⟩)
-- q22
#eval approvals ⟨10000000, false, false, true⟩ [] ⟨3000000, false⟩
-- q23
#eval approvals ⟨6000000, true, false, true⟩ [] ⟨300000, true⟩

-- q24: 0.1% of 6M = 6,000/day, 150 days, linked parts
#eval delayFine 6000 150 6000000
-- q25: 8M contract, 2M late part; huge rate*days to reach cap
#eval (delayFine 1000000000 1000 8000000, partialDelayFine 1000000000 1000 2000000)
-- q26: 6 days 4 hours = 148 hours
#eval (daysCharged 148, delayFine 5000 (daysCharged 148) 10000000)
-- q28/q29 storage charge as a function of days late (days late not determined by the model)
#eval (storageCharge 400000 50, storageCharge 400000 30, storageCharge 200000 20, storageCharge 200000 14)
