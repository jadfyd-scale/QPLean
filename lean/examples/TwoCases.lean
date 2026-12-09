import QPLean

/-!
# Two worked cases

Run from `20_QPLean/lean` after `lake build`:

    lake env lean examples/TwoCases.lean

Not part of the library: `lake build` does not compile this folder. Change the amounts or
dates below to try your own cases.

1. Varying a QAR 400M contract (Reg Art. 81): +30M, −10M, +25M. Net 45M, upward 55M,
   so the third order needs the Minister (no netting, reg-81.10).
2. The tender-bond gap (Reg Arts. 19, 22, 26): every step allowed, yet the 120-day tender
   bond expires 19 days before the performance bond is due. 139 days always covers.
-/

open QP QP.Gen QP.Semantics

/-- The Arabic words a span points at (normalised, as the kernel sees them). -/
def quote (s : Span) : String :=
  let ws := ((words.drop s.prov).head?.getD []).drop s.start |>.take s.len
  " ".intercalate (ws.map (vocab.getD · ""))

/-- Day 0 = Sunday 3 Jan 2027 (the Calendar file's anchor). -/
def date (d : Nat) : String := Id.run do
  let names := #["Sun","Mon","Tue","Wed","Thu","Fri","Sat"]
  let months := #[("Jan",31),("Feb",28),("Mar",31),("Apr",30),("May",31),("Jun",30),
                  ("Jul",31),("Aug",31),("Sep",30),("Oct",31),("Nov",30),("Dec",31)]
  let mut day := d + 3; let mut m := 0
  while m < 12 && day > (months.getD m ("",0)).2 do
    day := day - (months.getD m ("",0)).2; m := m + 1
  return s!"{names.getD (d % 7) ""} {day} {(months.getD m ("",0)).1} 2027 (day {d})"

/-! ══════════ EXAMPLE 1 · Varying a QAR 400M contract (Reg Art. 81) ══════════ -/

#eval s!"reg-81.2 says: {n_reg_81_2.statement}"
#eval s!"  …from the Arabic: «{quote ((n_reg_81_2.amounts.head?.map (·.span)).getD ⟨0,0,0⟩)}»"

def k400 : Contract := ⟨400000000, false, false, false⟩
def o1 : ChangeOrder := ⟨30000000, true⟩    -- +30M
def o2 : ChangeOrder := ⟨10000000, false⟩   -- −10M
def o3 : ChangeOrder := ⟨25000000, true⟩    -- +25M

#eval (approvals k400 [] o1, approvals k400 [o1] o2, approvals k400 [o1, o2] o3)
#eval s!"net change {(30 + 25 - 10 : Int)}M  ·  upward total {upTotal [o1, o2, o3] / 1000000}M"

-- The intuitive (wrong) answer: "net is only 45M, so the Head can sign order 3 alone".
-- The kernel proves it false:
example : approvals k400 [o1, o2] o3 ≠ some [.head] := by decide +kernel
-- Uncomment to watch Lean refuse to prove it ("decide proved that the proposition … is false"):
-- example : approvals k400 [o1, o2] o3 = some [.head] := by decide +kernel

-- The correct answer, checked by the kernel:
example : approvals k400 [o1, o2] o3 = some [.head, .minister] := by decide +kernel

-- And a general rule covers EVERY later increase on this contract, not just this one:
#check @minister_sticks

/-! ══════════ EXAMPLE 2 · The tender-bond gap (Reg Arts. 19, 22, 26) ══════════ -/

#eval s!"reg-19.2: {n_reg_19_2.statement}"
#eval s!"  …from the Arabic: «{quote ((n_reg_19_2.periods.head?.map (·.span)).getD ⟨0,0,0⟩)}»"

-- A tender whose bids close on Mon 4 Jan 2027. The Committee uses its right (reg-26.3)
-- to extend bid validity by 10 working days, and awards on the last valid day to a
-- foreign contractor, who is given the 5 extra working days (reg-22.3, reg-22.4).
def t : Award := { bidsDue := 1, validityExt := 10, notified := 105, foreign := true, bondExt := 5 }

#eval s!"bids due                 {date t.bidsDue}"
#eval s!"bids valid until         {date t.validityEnd}"
#eval s!"award notified           {date t.notified}"
#eval s!"tender bond expires      {date (t.bidsDue + tenderBondValidity)}  (120-day floor)"
#eval s!"performance bond due     {date t.perfBondDue}"
#eval s!"every step allowed? {t.allowed}   bond still in force on due date? {t.coveredBy tenderBondValidity}"

example : t.allowed = true ∧ t.coveredBy 120 = false := by decide +kernel

-- The fix: a validity of 139 days. Not by testing this one tender — the kernel proves it
-- for every award the Regulation allows (all bid dates, all extensions, all notice days).
#check @covered_by_139
#print axioms least_cover
