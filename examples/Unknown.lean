import QPLean

/-!
# Answers that say "unknown"

Run from the repo root after `lake build`:

    lake env lean examples/Unknown.lean

The bonds and variations models take every fact as given, so a fact nobody stated is
silently `false` or `0`. `Semantics/Partial.lean` lets a fact be missing (`none`). An answer is
then `known a`, or `unknown ms` naming the missing facts it turns on. A missing fact that
cannot change the answer is not named.

1. The QAR 750,000 supply tender of the second example in docs/GUIDE.md, asked without saying
   whether the bidder is a national micro company.
2. The third change order on a QAR 400M contract (+25M), asked without the earlier orders.
-/

open QP QP.Semantics QP.Semantics.Partial

/-! ## 1 · A QAR 750,000 supply tender, bidder unknown -/

/-- Everything about the tender is stated; nothing about the bidder. -/
def supply : PTender :=
  { value := some 750000, subject := some .other, competition := some false,
    headWaivedTender := some false, headWaivedPerf := some false }

#eval bondAsk .headMayWaiveTender supply   -- known false
#eval bondAsk .headMayWaivePerf supply     -- known false
#eval bondAsk .tenderBond supply           -- unknown [microCompany]
#eval bondAsk .perfBond supply             -- unknown [microCompany]

-- The Head's waivers do not depend on the bidder, so they are answered. The bonds do: a
-- national micro company owes neither (reg-108bis.1). The total model, given no bidder fact,
-- would read "not micro" and answer `true` without saying it guessed:
#eval tenderBondRequired {} ⟨750000, .other, false, false, false⟩ ⟨false⟩   -- true

-- State the fact and the answers are known:
#eval bondAsk .tenderBond { supply with microCompany := some false }   -- known true
#eval bondAsk .perfBond   { supply with microCompany := some false }   -- known true
#eval bondAsk .tenderBond { supply with microCompany := some true }    -- known false
#eval bondAsk .perfBond   { supply with microCompany := some true }    -- known false

-- With only the value stated, the answer names everything else the tender bond turns on.
-- The performance-bond waiver flag is not named: it cannot change the tender bond.
#eval bondAsk .tenderBond { value := some 750000 }
  -- unknown [subject, competition, headWaivedTender, microCompany]

-- At QAR 1M the micro exemption no longer reaches, so the bidder stops mattering:
#eval bondAsk .tenderBond { supply with value := some 1000000 }        -- known true

example : bondAsk .tenderBond supply = .unknown [.microCompany] := by decide +kernel

/-! ## 2 · A change order without its history -/

/-- A QAR 400M contract, not construction, not urgent: a +25M order. The earlier change
    orders are not stated. -/
def order3 : PVariation :=
  { value := some 400000000, construction := some false, urgent := some false,
    funds := some false, amount := some 25000000, up := some true }

#eval variationAsk order3                    -- unknown [earlierIncreases]

-- Only the earlier increases are named. Earlier decreases cannot change who approves an
-- increase: they are never netted (reg-81.10). State the history and the answer is known:
#eval variationAsk (order3.withHistory [⟨30000000, true⟩, ⟨10000000, false⟩])
  -- known (some [head, minister])    upward total 55M > 50M (`no_netting`)
#eval variationAsk (order3.withHistory [])
  -- known (some [head])              upward total 25M
#eval variationAsk { order3 with earlierUp := some 60000000 }
  -- known none                       85M is outside the 20% band, and not urgent construction

-- A decrease turns on the earlier decreases instead:
#eval variationAsk { order3 with up := some false }   -- unknown [earlierDecreases]

-- Without the contract value either, the band is unknown too:
#eval variationAsk { order3 with value := none }      -- unknown [contractValue, earlierIncreases]

example : variationAsk order3 = .unknown [.earlierIncreases] := by decide +kernel

/-! ## 3 · Why `known` can be trusted

`known a` means every way of filling in the missing facts gives `a`: proved for all inputs,
with amounts of any size (`variation_cover` shows a few representative amounts stand for all
of them). With every fact stated, the answer is the total model's. -/

#check @bond_sound
#check @variation_sound
#check @variation_agrees
#print axioms variation_sound
