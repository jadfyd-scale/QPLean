import QPLean.Semantics.Bonds
import QPLean.Semantics.BondGap
import QPLean.Semantics.Fines
import QPLean.Semantics.Variations

/-!
# QPLean.Semantics.Boundaries: every threshold, just below, at and just above

The models read their figures from the norms (`Figures`), and the `fig_` theorems pin each
figure's value and bound. That does not test the model's own comparator: a model can read
500,000 from reg-18.4 and still compare with `≤` where the Arabic says «تقل عن» (less than).
Nor does it test a figure the model derives, such as 139 days or QAR 250M.

So each theorem here runs a model just below, at and just above one threshold. The numbers are
written as literals on purpose: they are an independent check of the figure and of the
comparator. Each doc comment quotes the Arabic that fixes the expected answer. The expected
answers were read from the Arabic (`law/text.json`), not from running the model.

Amounts are whole riyals. Days are numbered as in `Calendar`: day 0 is a Sunday, Friday and
Saturday are off.
-/

namespace QP.Semantics.Boundary
open QP QP.Gen QP.Semantics

/-! ## Figures this file uses that `Figures` does not pin -/

/-- reg-81.4 (Reg 81 ¶2): «بنسبة تزيد على (20%) عشرين في المائة من قيمة العقد أو مدته». -/
theorem fig_reg_81_4_amounts : n_reg_81_4.amounts.map Amount.fig = [(20, .percent, .moreThan)] := by
  decide +kernel

/-- reg-81.5 (Reg 81 ¶3): «بالتخفيض بنسبة تزيد على (20) عشرين في المائة من قيمة العقـد أو مدته». -/
theorem fig_reg_81_5_amounts : n_reg_81_5.amounts.map Amount.fig = [(20, .percent, .moreThan)] := by
  decide +kernel

/-- reg-78.1 (Reg 78 ¶1): «خلال مدة أقصاها خمسة عشر يوماً من تاريخ إخطاره بالرفض». reg-78.3
    (¶2): «بعد انقضاء مدة الخمسة عشر يوماً». The storage model does not use this period; it
    takes the days of delay as given. -/
theorem fig_reg_78_withdrawal :
    n_reg_78_1.periods.map Period.fig = [(15, .days, .atMost)] ∧
    n_reg_78_3.periods.map Period.fig = [(15, .days, .moreThan)] := by
  decide +kernel

/-! ## Bonds (Reg Arts. 18, 21, 108 bis) -/

/-- An ordinary tender of value `v`: no waiver granted, not a competition. -/
def plain (v : Nat) (s : Subject := .other) : Tender := ⟨v, s, false, false, false⟩

/-- **5% tender bond cap** (reg-18.2, Reg 18 ¶1): «بما لا يجاوز (5%) خمسة في المائة من القيمة
    التقديرية». "Not exceeding": exactly 5% is allowed. On QAR 1,000,000: 49,999 and 50,000
    pass, 50,001 fails. On QAR 999,999 (5% = 49,999.95): 49,999 passes, 50,000 fails. -/
theorem tender_bond_5pc :
    tenderBondOk 49999 1000000 = true ∧ tenderBondOk 50000 1000000 = true ∧
    tenderBondOk 50001 1000000 = false ∧
    tenderBondOk 49999 999999 = true ∧ tenderBondOk 50000 999999 = false := by
  decide +kernel

/-- **5% per item** (reg-18.5, Reg 18 ¶4): «بما لا يجاوز (5%) خمسة في المائة من القيمة التقديرية
    لكل بند على حده». The test `Eval.caseD` applies to each item, at 199,999 / 200,000 / 200,001
    riyals of bond on a QAR 4,000,000 item. -/
theorem tender_bond_item_5pc :
    decide (100 * 199999 ≤ tenderBondItemPct * 4000000) = true ∧
    decide (100 * 200000 ≤ tenderBondItemPct * 4000000) = true ∧
    decide (100 * 200001 ≤ tenderBondItemPct * 4000000) = false := by
  decide +kernel

/-- **10% performance bond floor** (reg-21.1, Reg 21 ¶1): «بمبلغ لا يقل عن (10%) عشرة في المائة
    من قيمة العقد». "Not less than": exactly 10% is enough. On QAR 1,000,000: 99,999 fails,
    100,000 and 100,001 pass. On QAR 999,999 (10% = 99,999.9): 99,999 fails, 100,000 passes. -/
theorem perf_bond_10pc :
    perfBondOk 99999 1000000 = false ∧ perfBondOk 100000 1000000 = true ∧
    perfBondOk 100001 1000000 = true ∧
    perfBondOk 99999 999999 = false ∧ perfBondOk 100000 999999 = true := by
  decide +kernel

/-- **QAR 500,000, the Head's tender-bond waiver** (reg-18.4, Reg 18 ¶3.3): «المناقصات التي تقل
    قيمتها عن (500,000) ريال». "Less than": the Head may waive at 499,999, not at 500,000 or
    500,001. The other cases (¶3.1, ¶3.2) are by subject, at any value. -/
theorem head_tender_waiver_500k :
    headMayWaiveTender (plain 499999) = true ∧ headMayWaiveTender (plain 500000) = false ∧
    headMayWaiveTender (plain 500001) = false ∧
    headMayWaiveTender (plain 500000 .consultancy) = true ∧
    headMayWaiveTender (plain 500000 .technicalResearchMedia) = true ∧
    headMayWaiveTender (plain 499999 .warrantyMaintenance) = true ∧
    headMayWaiveTender (plain 500000 .warrantyMaintenance) = false := by
  decide +kernel

/-- **QAR 500,000, the Head's performance-bond waiver** (reg-21.6, Reg 21 ¶5.3): «إذا كانت قيمة
    العملية تقل عن (500,000) ريال». Same comparator. Warranty and maintenance (¶5.4) can be
    waived at any value. -/
theorem head_perf_waiver_500k :
    headMayWaivePerf (plain 499999) = true ∧ headMayWaivePerf (plain 500000) = false ∧
    headMayWaivePerf (plain 500001) = false ∧
    headMayWaivePerf (plain 500000 .warrantyMaintenance) = true ∧
    headMayWaivePerf (plain 50000000 .warrantyMaintenance) = true := by
  decide +kernel

/-- **QAR 1,000,000, the micro exemption** (reg-108bis.1, Reg 108 bis ¶1): «في المناقصات التي
    تقل قيمتها عن مليون ريال، تُعفى الشركات متناهية الصغر الوطنية، من تقديم التأمين المؤقت
    والنهائي». "Less than": a national micro company is exempt at 999,999, not at 1,000,000
    or 1,000,001. Ordinary bidders are never exempt by this rule. -/
theorem micro_exempt_1M :
    microExempt {} (plain 999999) ⟨true⟩ = true ∧ microExempt {} (plain 1000000) ⟨true⟩ = false ∧
    microExempt {} (plain 1000001) ⟨true⟩ = false ∧ microExempt {} (plain 999999) ⟨false⟩ = false := by
  decide +kernel

/-- The same threshold seen through both bonds, for a national micro company with no waiver:
    neither bond at 999,999; both at 1,000,000. -/
theorem micro_bonds_1M :
    tenderBondRequired {} (plain 999999) ⟨true⟩ = false ∧ perfBondRequired {} (plain 999999) ⟨true⟩ = false ∧
    tenderBondRequired {} (plain 1000000) ⟨true⟩ = true ∧ perfBondRequired {} (plain 1000000) ⟨true⟩ = true := by
  decide +kernel

/-! ## Bid validity and the bond timeline (Reg Arts. 19, 22, 26) -/

/-- An award: bids due on `due`, validity extended by `ext` working days, the winner notified
    on `n`, foreign or not, the bond period extended by `bx` working days. -/
def aw (due ext n : Nat) (f : Bool) (bx : Nat) : Award := ⟨due, ext, n, f, bx⟩

/-- **90 days of bid validity** (reg-26.1, Reg 26 ¶1): «تكون مدة سريان العطاءات تسعين يوماً من
    تاريخ انتهاء المدة المقررة لتقدمها». Bids due Tuesday, day 2, are valid to day 92. An award
    notified on day 91 or 92 is within validity; on day 93 it is not. Days 91 to 93 are all
    working days, so only the 90-day count decides. -/
theorem bid_validity_90 :
    (aw 2 0 91 false 0).allowed = true ∧ (aw 2 0 92 false 0).allowed = true ∧
    (aw 2 0 93 false 0).allowed = false ∧ (aw 2 0 92 false 0).validityEnd = 92 := by
  decide +kernel

/-- **10 working days of validity extension** (reg-26.3, Reg 26 ¶2): «مدّ سريان صلاحية العطاءات
    ... بما لا يتجاوز عشرة أيام عمل». "Not exceeding": 9 and 10 are allowed, 11 is not. From
    day 92 (Monday), ten working days end on day 106, fourteen calendar days later. Ten
    calendar days would end on day 102. -/
theorem validity_ext_10wd :
    (aw 2 9 105 false 0).allowed = true ∧ (aw 2 10 106 false 0).allowed = true ∧
    (aw 2 11 106 false 0).allowed = false ∧
    (aw 2 9 106 false 0).allowed = false ∧ (aw 2 10 0 false 0).validityEnd = 106 := by
  decide +kernel

/-- **5 working days of bond-period extension** (reg-22.4, Reg 22 ¶2): «مد المهلة المحددة لتقديم
    التأمين النهائي ... بما لا يجاوز خمسة أيام عمل». 4 and 5 are allowed, 6 is not. -/
theorem bond_ext_5wd :
    (aw 2 0 92 false 4).allowed = true ∧ (aw 2 0 92 false 5).allowed = true ∧
    (aw 2 0 92 false 6).allowed = false := by
  decide +kernel

/-- **15 working days, not 15 days** (reg-22.1, Reg 22 ¶1): «خلال خمسة عشر يوم عمل من اليوم التالي
    لإخطاره بالترسية». Counted from the next day, Friday and Saturday skipped. Notified on a
    Sunday (day 0), the bond is due on day 21; notified on a Thursday (day 4), on day 25. -/
theorem perf_bond_15wd :
    (aw 0 0 0 false 0).perfBondDue = 21 ∧ (aw 0 0 4 false 0).perfBondDue = 25 ∧
    addWorkdays 0 14 = 18 ∧ addWorkdays 0 16 = 22 := by
  decide +kernel

/-- **20 working days for a foreign contractor** (reg-22.3, Reg 22 ¶1): «أن يكون تقديم التأمين
    خلال عشرين يوم عمل تبدأ من اليوم التالي لإخطاره بالترسية». Notified on a Sunday (day 0),
    the bond is due on day 28; with the 5-day extension, on day 35. -/
theorem perf_bond_foreign_20wd :
    (aw 0 0 0 true 0).perfBondDue = 28 ∧ (aw 0 0 0 true 5).perfBondDue = 35 := by
  decide +kernel

/-- **The working week** (`Calendar`). Not in the Law or the Regulation: the model's
    assumption that the government works Sunday to Thursday. Thursday is a working day,
    Friday and Saturday are not, Sunday is. -/
theorem Lemmas.working_week :
    isWorkday 4 = true ∧ isWorkday 5 = false ∧ isWorkday 6 = false ∧ isWorkday 7 = true ∧
    nextWorkday 5 = 7 ∧ nextWorkday 6 = 7 ∧ nextWorkday 4 = 4 := by
  decide +kernel

/-- **The 120-day tender-bond floor** (reg-19.2, Reg 19 ¶1): «على ألا تقل مدة سريانه عن (120)
    مائة وعشرين يوماً من التاريخ المحدد لتسليم العطاءات». A bond valid 120 days from day 1 runs
    to day 121. Bids due day 1, a foreign winner notified on day 91 with a 2-day extension:
    the bond is due on day 121, and 120 days cover it. With a 3-day extension it is due on
    day 122, and they do not. With a 1-day extension, 119 days already cover it. -/
theorem tender_bond_floor_120 :
    (aw 1 0 91 true 2).allowed = true ∧ (aw 1 0 91 true 2).perfBondDue = 121 ∧
    (aw 1 0 91 true 2).coveredBy 119 = false ∧ (aw 1 0 91 true 2).coveredBy 120 = true ∧
    (aw 1 0 91 true 3).coveredBy 120 = false ∧ (aw 1 0 91 true 1).coveredBy 119 = true ∧
    (aw 1 0 91 true 2).coveredBy tenderBondValidity = true := by
  decide +kernel

/-- **139 days, the derived figure** (`BondGap.least_cover`). Not in the text: it adds up
    reg-26.1 (90 days), reg-26.3 (10 working days), reg-22.3 (20 working days) and reg-22.4
    (5 working days). By hand: bids due Monday, day 1; validity ends on day 91 (a Sunday),
    extended by ten working days to day 105; the foreign winner, notified that day, has 25
    working days, to day 140, the 139th day after the bid deadline. 138 days do not cover it,
    139 and 140 do. -/
theorem least_cover_139 :
    worstAward.perfBondDue = (aw 1 10 105 true 5).perfBondDue ∧ (aw 1 10 105 true 5).allowed = true ∧
    (aw 1 10 105 true 5).validityEnd = 105 ∧ (aw 1 10 105 true 5).perfBondDue = 140 ∧
    (aw 1 10 105 true 5).coveredBy 138 = false ∧ (aw 1 10 105 true 5).coveredBy 139 = true ∧
    (aw 1 10 105 true 5).coveredBy 140 = true := by
  decide +kernel

/-! ## Delay fines and storage (Reg Arts. 78, 80) -/

/-- **10% cap on delay fines** (reg-80.3, Reg 80 ¶1.1): «غرامة عن كل يوم أو جزء من اليوم، بما لا
    يجاوز (10%) عشرة في المائة من القيمة الإجمالية للعقد». QAR 10,000 a day on a QAR 1,000,000
    contract: 9 days 90,000; 10 days 100,000, exactly the cap, which is allowed; 11 days stays
    at 100,000. -/
theorem delay_cap_10pc :
    delayFine 10000 9 1000000 = 90000 ∧ delayFine 10000 10 1000000 = 100000 ∧
    delayFine 10000 11 1000000 = 100000 := by
  decide +kernel

/-- **10% cap on the late part** (reg-80.4, Reg 80 ¶1.2): «وبحد أقصى (10%) عشرة في المائة من قيمة
    الأصناف أو مقاولات الأعمال أو الخدمات التي تأخر المتعاقد في توريدها أو تنفيذها». The same
    figures on a late part worth QAR 1,000,000. -/
theorem partial_delay_cap_10pc :
    partialDelayFine 10000 9 1000000 = 90000 ∧ partialDelayFine 10000 10 1000000 = 100000 ∧
    partialDelayFine 10000 11 1000000 = 100000 := by
  decide +kernel

/-- **One hour late is a day late** (reg-80.3, Reg 80 ¶1.1): «عن كل يوم أو جزء من اليوم». No
    delay, no day; 1 to 24 hours, one day; 25 to 48, two; 49, three. -/
theorem Lemmas.part_of_day_boundaries :
    daysCharged 0 = 0 ∧ daysCharged 1 = 1 ∧ daysCharged 23 = 1 ∧ daysCharged 24 = 1 ∧
    daysCharged 25 = 2 ∧ daysCharged 47 = 2 ∧ daysCharged 48 = 2 ∧ daysCharged 49 = 3 := by
  decide +kernel

/-- **1% a day, 30 days at most: the 30% storage cap** (reg-78.2, Reg 78 ¶1): «مصروفات تخزين بواقع
    (1%) واحد في المائة من قيمة الأصناف عن كل يوم تأخير وبحد أقصى ثلاثين يوماً». On items worth
    QAR 1,000,000: one day 10,000; 29 days 290,000; 30 days 300,000; 31 days still 300,000. -/
theorem storage_30_days :
    storageCharge 1000000 1 = 10000 ∧ storageCharge 1000000 29 = 290000 ∧
    storageCharge 1000000 30 = 300000 ∧ storageCharge 1000000 31 = 300000 := by
  decide +kernel

/-! ## Varying a contract (Reg Art. 81) -/

def up (a : Nat) : ChangeOrder := ⟨a, true⟩
def down (a : Nat) : ChangeOrder := ⟨a, false⟩

/-- A contract of value `v`, neither construction nor urgent, funds available. -/
def plainK (v : Nat) : Contract := ⟨v, false, false, true⟩
/-- An urgent, funded construction contract of value `v` (the reg-81.4 route is open). -/
def urgentK (v : Nat) : Contract := ⟨v, true, true, true⟩

/-- **The 20% band, upward** (reg-81.1, Reg 81 ¶1): «بنسبة لا تزيد على (20) عشرين في المائة من
    قيمة العقد أو مدته». "Not more than": exactly 20% is within. Beyond it, reg-81.4 (¶2):
    «بالزيادة بنسبة تزيد على (20%)», only for urgent construction, with the Minister and the
    contractor. On QAR 100M: 19,999,999 and 20,000,000 go to the Head; 20,000,001 has no route
    on an ordinary contract, and needs the Minister and the contractor on urgent construction. -/
theorem band_20pc_up :
    approvals (plainK 100000000) [] (up 19999999) = some [.head] ∧
    approvals (plainK 100000000) [] (up 20000000) = some [.head] ∧
    approvals (plainK 100000000) [] (up 20000001) = none ∧
    approvals (urgentK 100000000) [] (up 20000000) = some [.head] ∧
    approvals (urgentK 100000000) [] (up 20000001) = some [.head, .minister, .contractor] := by
  decide +kernel

/-- **The 20% band, downward** (reg-81.5, Reg 81 ¶3): «يجوز للجهة الحكومية ... وبموافقة المتعاقد،
    تعديل ... بالتخفيض بنسبة تزيد على (20)». On QAR 100M: a cut of 20,000,000 is the Head's; a
    cut of 20,000,001 is the Government Body's, with the contractor's consent. -/
theorem band_20pc_down :
    approvals (plainK 100000000) [] (down 19999999) = some [.head] ∧
    approvals (plainK 100000000) [] (down 20000000) = some [.head] ∧
    approvals (plainK 100000000) [] (down 20000001) = some [.govBody, .contractor] := by
  decide +kernel

/-- **QAR 50M upward** (reg-81.2, Reg 81 ¶1): «فإذا تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000)
    خمسين مليون ريال وجب الحصول على موافقة الوزير». "Exceeds": exactly 50M does not need the
    Minister, 50,000,001 does. On a QAR 400M contract (band 80M). The total counts earlier
    increases: 50M already granted, then one riyal more, needs the Minister. -/
theorem minister_50M :
    approvals (plainK 400000000) [] (up 49999999) = some [.head] ∧
    approvals (plainK 400000000) [] (up 50000000) = some [.head] ∧
    approvals (plainK 400000000) [] (up 50000001) = some [.head, .minister] ∧
    approvals (plainK 400000000) [up 50000000] (up 1) = some [.head, .minister] ∧
    approvals (plainK 400000000) [up 25000000] (up 25000000) = some [.head] := by
  decide +kernel

/-- **QAR 50M does not apply to decreases**: «مجموع التعديل بالزيادة», the upward total only.
    A cut of 50,000,001 on QAR 400M is within the band and goes to the Head alone. -/
theorem minister_50M_not_down :
    approvals (plainK 400000000) [] (down 50000001) = some [.head] ∧
    approvals (plainK 400000000) [down 50000000] (down 1) = some [.head] := by
  decide +kernel

/-- **QAR 250M, the derived figure** (`no_minister_up_to_250M`). 20% of 250M is 50M, and
    «تجاوز» needs more than 50M, so up to QAR 250M the Minister never bites inside the band.
    In whole riyals the edge is sharper: 20% of 250,000,004 is 50,000,000.8, so an increase of
    50,000,001 is still outside the band; at 250,000,005 it is inside, and needs the Minister. -/
theorem threshold_250M :
    ministerAbove * 100 / variationBandPct = 250000000 ∧
    approvals (plainK 250000000) [] (up 50000000) = some [.head] ∧
    approvals (plainK 250000000) [] (up 50000001) = none ∧
    approvals (plainK 250000004) [] (up 50000001) = none ∧
    approvals (plainK 250000005) [] (up 50000001) = some [.head, .minister] := by
  decide +kernel

/-- In whole riyals, the least contract value at which the Minister can be needed inside the
    band is QAR 250,000,005. -/
theorem Lemmas.least_value_minister_in_band (v t : Nat) (hb : 100 * t ≤ 20 * v) (ht : t > 50000000) :
    250000005 ≤ v := by
  omega

end QP.Semantics.Boundary
