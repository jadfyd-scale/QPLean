import QPLean
-- `lake env lean Axioms.lean`: the axioms each headline theorem depends on.
-- No `sorryAx` means fully proved. `propext`, `Quot.sound` and `Classical.choice` are Lean's
-- standard axioms. `decide +kernel` adds none: the kernel evaluates the check itself.
-- Text, references, norms
#print axioms QP.Gen.numbering
#print axioms QP.Gen.references
#print axioms QP.Gen.norm_spans
#print axioms QP.Gen.coverage
#print axioms QP.Gen.markers
#print axioms QP.Gen.precedence_acyclic
-- Figures and models
#print axioms QP.Semantics.fig_reg_19_2_periods
#print axioms QP.Semantics.actors
#print axioms QP.Semantics.least_cover
#print axioms QP.Semantics.bidder_specific_band
#print axioms QP.Semantics.head_waiver_reaches_perf_bond
#print axioms QP.Semantics.no_netting
#print axioms QP.Semantics.no_minister_for_decreases
#print axioms QP.Semantics.minister_sticks
#print axioms QP.Semantics.en_reading_differs
#print axioms QP.Semantics.storage_le_30pc
