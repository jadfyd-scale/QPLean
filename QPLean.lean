-- QPLean: the Qatar procurement Law and Executive Regulation in Lean 4, law first.
-- Core: the types (text, references, norms, graphs).
import QPLean.Core.Text
import QPLean.Core.Refs
import QPLean.Core.Norm
import QPLean.Core.Graph
-- Gen: the generated text and norms, with the kernel-checked results.
import QPLean.Gen.Checks
-- Semantics: models that compute with the norms' figures.
import QPLean.Semantics.Figures
import QPLean.Semantics.Calendar
import QPLean.Semantics.BondGap
import QPLean.Semantics.Bonds
import QPLean.Semantics.Fines
import QPLean.Semantics.Variations
-- Checks on the models: boundary tests for every threshold, and exhaustive sweeps.
import QPLean.Semantics.Boundaries
import QPLean.Semantics.Sweeps
-- Answers that say "unknown" when a fact the answer turns on is missing: the generic front end,
-- then the bonds and variations models over it.
import QPLean.Semantics.Answer
import QPLean.Semantics.Partial
-- Answers read from the norms' typed fields (steps, periods, amounts), with whole-pack checks.
import QPLean.Semantics.Query
-- Eval: the answer key for the auditor's lean_oracle eval set.
import QPLean.Eval.Cases
