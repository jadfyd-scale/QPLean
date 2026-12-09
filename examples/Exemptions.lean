import QPLean

/-!
# Which exemptions reach a tender's bond?

Run from the repo root after `lake build`:

    lake env lean examples/Exemptions.lean

The duty to lodge a tender bond is stated twice: Law Art. 13 ¶1 (law-13.1) and Reg Art. 18 ¶1
(reg-18.1). Exceptions to it sit in five other places, in both instruments. Nobody lists them by
hand here. Each encoder recorded an exception as an edge, quoting the Arabic words that make it
one, and the query below collects every edge that points at either duty.

Then a QAR 750,000 supply tender is run through the bonds model, which applies three of those
exceptions. The last check names the two the model does not apply yet.
-/

open QP QP.Gen QP.Semantics

/-- The position of a norm, by id. -/
def at_ (id : String) : Nat := (norms.findIdx? (·.id == id)).getD 0

/-- Every norm that prevails over `id`: an exception to it, or a provision that overrides it.
    Read from the generated graph (`precedence`, built from the links between norms). -/
def exceptionsTo (id : String) : List String :=
  (precedence links).filterMap fun (lo, hi) =>
    if lo == at_ id then (norms[hi]?).map (·.id) else none

def say (id : String) : String :=
  match norms.find? (·.id == id) with
  | some n => s!"{n.id}: {n.statement}"
  | none => s!"{id}: (not found)"

/-! ## 1 · The exceptions, collected from the graph -/

#eval exceptionsTo "law-13.1"   -- the Law's tender-bond duty
#eval exceptionsTo "reg-18.1"   -- the Regulation's tender-bond duty
#eval ((exceptionsTo "law-13.1" ++ exceptionsTo "reg-18.1").map say)

/-- Pinned: if an encoder adds, removes or retargets an exception edge, this stops compiling. -/
theorem tender_bond_exceptions :
    exceptionsTo "law-13.1" = ["law-7.4", "law-8bis.1", "law-14.1"] ∧
    exceptionsTo "reg-18.1" = ["reg-18.4", "reg-108bis.1"] := by decide +kernel

/-! ## 2 · A QAR 750,000 supply tender -/

def supply : Tender :=
  { value := 750000, subject := .other, competition := false,
    headWaivedTender := false, headWaivedPerf := false }

def ordinary : Bidder := ⟨false⟩
def micro    : Bidder := ⟨true⟩    -- a national micro-sized company (reg-108bis.4)

#eval s!"Head may waive the tender bond (reg-18.4)?      {headMayWaiveTender supply}"
#eval s!"Head may waive the performance bond (reg-21.6)? {headMayWaivePerf supply}"
#eval s!"ordinary bidder owes  tender bond {tenderBondRequired {} supply ordinary} · performance bond {perfBondRequired {} supply ordinary}"
#eval s!"micro company owes    tender bond {tenderBondRequired {} supply micro} · performance bond {perfBondRequired {} supply micro}"

-- So "bonds required from all bidders" is wrong for this tender, and the Head cannot fix
-- it with a waiver. The general theorem covers every tender from QAR 500,000 to 1M:
#check @bidder_specific_band

-- Change the subject and the answer changes: for warranty and maintenance the Head may
-- waive the performance bond (reg-21.6) but still not the tender bond (reg-18.4).
#eval let t := { supply with subject := .warrantyMaintenance }
      (headMayWaiveTender t, headMayWaivePerf t)

/-! ## 3 · What the model does not apply yet -/

/-- The exceptions the bonds model applies (`Semantics/Bonds.lean`). -/
def modelled : List String := ["law-7.4", "reg-18.4", "reg-108bis.1"]

/-- The graph finds two exceptions the model leaves out: the tender method (law-8bis.1: no
    tender bond in a practice or direct agreement) and the Law's own SME route (law-14.1: a
    Head's decision on a Qatar Development Bank undertaking). Both are in the rules; the
    model's `Tender` has no field for them yet. -/
theorem not_yet_modelled :
    (exceptionsTo "law-13.1" ++ exceptionsTo "reg-18.1").filter (!modelled.contains ·) =
      ["law-8bis.1", "law-14.1"] := by decide +kernel
