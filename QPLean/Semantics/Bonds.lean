import QPLean.Semantics.Figures

/-!
# QPLean.Semantics.Bonds: bond amounts and exemptions (Reg. Arts. 18, 21, 108 bis)

Amounts are whole riyals. A percentage limit "not exceeding p% of v" is written
`100 * x ≤ p * v`, which avoids division and rounding. Figures come from `Figures`.

**Correction to the first version of this file** (built from the MoF rule pack, commit
9781c25, in 08_Rulepack/lean). That model proved
`head_waiver_leaves_perf_bond`: the Head's waiver covers only the tender bond. The
Regulation says otherwise. Art. 21 ¶5 (reg-21.6) lets the Head, before tendering, exempt
the performance bond **in whole or in part**, for consultancy; technical, research, media,
sponsorship and marketing services; operations under QAR 500,000; and warranty and
maintenance services. The rule pack had no rule for that paragraph, so the model never saw it.
`head_waiver_reaches_perf_bond` below replaces the false theorem.
-/

namespace QP.Semantics

/-- reg-18.2: the tender bond is at most `tenderBondPct` (5%) of the estimated value. -/
def tenderBondOk (bond estimated : Nat) : Bool := decide (100 * bond ≤ tenderBondPct * estimated)

/-- reg-21.1: the performance bond is at least `perfBondPct` (10%) of the contract value. -/
def perfBondOk (bond contract : Nat) : Bool := decide (perfBondPct * contract ≤ 100 * bond)

/-- **Per-item bonds never exceed the whole-tender cap.** reg-18.5 lets divisible supply
    tenders fix the bond per item, at most `tenderBondItemPct` of each item's estimated
    value. Whatever items a bidder bids for (reg-18.6: a bond for each), the bonds together
    stay within the whole-tender cap of reg-18.2 on those items. -/
theorem per_item_within_cap (items : List (Nat × Nat))
    (h : ∀ p ∈ items, 100 * p.1 ≤ tenderBondItemPct * p.2) :
    tenderBondOk (items.map (·.1)).sum (items.map (·.2)).sum = true := by
  rw [tenderBondItemPct_eq] at h
  unfold tenderBondOk
  rw [tenderBondPct_eq]
  apply decide_eq_true
  induction items with
  | nil => simp
  | cons p ps ih =>
      have hp := h p (List.mem_cons_self ..)
      have hs := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ## Exemptions -/

/-- The subject of an operation, as reg-18.4 and reg-21.6 sort it. -/
inductive Subject where
  | consultancy             -- «الخدمات الاستشارية»
  | technicalResearchMedia  -- technical, research, media, sponsorship and marketing services
  | warrantyMaintenance     -- «خدمات الضمان والصيانة»: reg-21.6 only
  | other
  deriving DecidableEq, Repr

structure Tender where
  value : Nat           -- the operation's (estimated) value
  subject : Subject
  competition : Bool    -- Law Art. 7: bond provisions do not apply to the Competition (not yet encoded)
  headWaivedTender : Bool  -- the Head granted the reg-18.4 waiver before tendering
  headWaivedPerf : Bool    -- the Head granted the reg-21.6 waiver (taken as total) before tendering
  deriving Repr

structure Bidder where
  nationalMicro : Bool  -- national micro-sized company (reg-108bis.4: MoEC Decision 250/2018)
  deriving Repr

/-- reg-108bis.5: the Minister may amend the amounts in Art. 108 bis, so the threshold is a
    parameter. Its default is the figure in force (`microBondCap`). -/
structure SmeAmounts where
  microCap : Nat := microBondCap

/-- reg-18.4: the cases where the Head may waive the tender bond. -/
def headMayWaiveTender (t : Tender) : Bool :=
  t.subject == .consultancy || t.subject == .technicalResearchMedia ||
  decide (t.value < headTenderWaiverBelow)

/-- reg-21.6: the cases where the Head may waive the performance bond. One more than reg-18.4. -/
def headMayWaivePerf (t : Tender) : Bool :=
  t.subject == .consultancy || t.subject == .technicalResearchMedia ||
  decide (t.value < headPerfWaiverBelow) || t.subject == .warrantyMaintenance

/-- reg-108bis.1: national micro companies owe neither bond below the threshold. -/
def microExempt (m : SmeAmounts) (t : Tender) (b : Bidder) : Bool :=
  b.nationalMicro && decide (t.value < m.microCap)

/-- reg-18.1, less the exceptions reg-18.4 and reg-108bis.1 (a waiver counts only where
    the Head may grant it). -/
def tenderBondRequired (m : SmeAmounts) (t : Tender) (b : Bidder) : Bool :=
  !t.competition && !(t.headWaivedTender && headMayWaiveTender t) && !microExempt m t b

/-- reg-21.2, less the exceptions reg-21.6 and reg-108bis.1. -/
def perfBondRequired (m : SmeAmounts) (t : Tender) (b : Bidder) : Bool :=
  !t.competition && !(t.headWaivedPerf && headMayWaivePerf t) && !microExempt m t b

/-- **A band where both bonds depend on who bids.** For an ordinary works or supply tender
    from QAR 500,000 up to the micro threshold, the Head can waive neither bond, yet a
    national micro company owes neither. So the tender documents need a bidder-specific
    exemption clause; a flat "bonds required from all bidders" is wrong for these tenders. -/
theorem bidder_specific_band (m : SmeAmounts) (t : Tender)
    (hs : t.subject = .other) (hc : t.competition = false)
    (lo : 500000 ≤ t.value) (hi : t.value < m.microCap) :
    headMayWaiveTender t = false ∧ headMayWaivePerf t = false ∧
    tenderBondRequired m t ⟨false⟩ = true ∧ tenderBondRequired m t ⟨true⟩ = false ∧
    perfBondRequired m t ⟨false⟩ = true ∧ perfBondRequired m t ⟨true⟩ = false := by
  have : ¬ t.value < 500000 := by omega
  simp [headMayWaiveTender, headMayWaivePerf, tenderBondRequired, perfBondRequired, microExempt,
    headTenderWaiverBelow_eq, headPerfWaiverBelow_eq, hs, hc, this, hi]

/-- **The Head's waiver reaches the performance bond** (reg-21.6). A QAR 2M consultancy
    tender, waived on both counts: an ordinary bidder owes neither bond. -/
theorem head_waiver_reaches_perf_bond :
    let t : Tender := ⟨2000000, .consultancy, false, true, true⟩
    perfBondRequired {} t ⟨false⟩ = false ∧ tenderBondRequired {} t ⟨false⟩ = false := by
  decide +kernel

/-- **The two waivers differ on warranty and maintenance.** For warranty and maintenance
    services of QAR 500,000 or more, the Head may waive the performance bond (reg-21.6)
    but not the tender bond (reg-18.4). -/
theorem warranty_waiver_asymmetry (t : Tender) (hs : t.subject = .warrantyMaintenance)
    (lo : 500000 ≤ t.value) : headMayWaivePerf t = true ∧ headMayWaiveTender t = false := by
  have : ¬ t.value < 500000 := by omega
  simp [headMayWaiveTender, headMayWaivePerf, headTenderWaiverBelow_eq, headPerfWaiverBelow_eq, hs, this]

end QP.Semantics
