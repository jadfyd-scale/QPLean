"""Builds bench/questions.jsonl and bench/key.jsonl and checks every Arabic quote
against law/text.json. Kept outside the bench folder on purpose."""
import json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BENCH = os.path.join(ROOT, "bench")
T = json.load(open(os.path.join(ROOT, "law", "text.json")))
ART = {a["key"]: a for a in T["articles"]}

YN = "yes/no"
YND = "yes/no, or 'depends on <fact>' followed by the answer for each value of that fact"
YND_AR = "نعم/لا، أو «يتوقف على <الواقعة>» مع بيان الإجابة في كل حالة"
QAR = "number in QAR"
BONDS = "list drawn from {tender bond, performance bond}; empty list if none"


def C(inst, art, para, quote, item=None):
    c = {"instrument": inst, "article": str(art), "paragraph": para}
    if item is not None:
        c["item"] = item
    c["arabic_quote"] = quote
    return c


Q = []  # (question dict, key dict)


def add(id, lang, area, question, fmt, answer, citations, reasoning, confidence="high",
        note=None, depends_on=None, by_case=None):
    Q.append((
        {"id": id, "lang": lang, "area": area, "question": question, "answer_format": fmt},
        {"id": id, "answer": answer, "depends_on": depends_on, "answers_by_case": by_case,
         "citations": citations, "reasoning": reasoning, "confidence": confidence, "note": note},
    ))


# ---------------------------------------------------------------- modelled
add("q01", "en", "modelled",
    "A ministry is preparing a public tender to supply laboratory equipment with an estimated value of QAR 3,400,000. "
    "The Competent Department is fixing the tender bond in the announcement conditions. What is the highest tender bond amount it may set?",
    QAR, 170000,
    [C("reg", 18, 1, "بما لا يجاوز (5%) خمسة في المائة من القيمة التقديرية")],
    "The tender bond may not exceed 5% of the estimated value. 5% of 3,400,000 is 170,000.")

add("q02", "en", "modelled",
    "A public tender for road-marking works had an estimated value of QAR 3,000,000 and was awarded, on a bid of QAR 3,250,000, "
    "which is the contract value. The tender conditions set the performance bond at the lowest level the Regulation allows. "
    "What is that performance bond amount?",
    QAR, 325000,
    [C("reg", 21, 1, "بمبلغ لا يقل عن (10%) عشرة في المائة من قيمة العقد"),
     C("reg", 47, 3, "وفي الحالات التي تكون فيها قيمة العطاء الأفضل أعلى من القيمة التقديرية، يجوز للجنة الترسية على صاحبه")],
    "The performance bond is at least 10% of the contract value, not of the estimated value. "
    "Award above the estimate is allowed, so the base is 3,250,000 and the minimum is 325,000.",
    note="Trap: 10% of the estimated value (300,000) is wrong.")

add("q03", "ar", "modelled",
    "تُعدّ جهة حكومية لطرح مناقصة عامة لتوريد أثاث مكتبي بقيمة تقديرية قدرها 500,000 ريال قطري بالضبط. "
    "قبل الإعلان عن المناقصة، رفعت الإدارة المختصة توصية مسببة إلى الرئيس بإعفاء المناقصين من تقديم التأمين المؤقت استناداً إلى قيمة المناقصة. "
    "هل يجوز للرئيس الموافقة على هذا الإعفاء؟",
    "نعم/لا", "no",
    [C("reg", 18, 3, "المناقصات التي تقل قيمتها عن (500,000) ريال.", item=3),
     C("reg", 18, 3, "الإعفاء قبل الطرح من تقديم التأمين المؤقت في الحالات الآتية")],
    "The value ground for waiving the tender bond covers only tenders whose value is less than QAR 500,000. "
    "A tender of exactly 500,000 is not less than 500,000, and office furniture is not one of the service categories in items 1 and 2.",
    note="Boundary case at the 500,000 threshold.")

add("q04", "en", "modelled",
    "A public tender for cleaning services with an estimated value of QAR 420,000 was announced on the Unified Website of State Procurement last week, "
    "and the announcement requires a tender bond. Two prospective bidders now ask the Head to waive the tender bond, and the Competent Department supports "
    "this with a reasoned recommendation. May the Head grant the waiver at this stage?",
    YN, "no",
    [C("reg", 18, 3, "ويجوز بموافقة الرئيس، بناءً على توصية مسببة من الإدارة المختصة الإعفاء قبل الطرح من تقديم التأمين المؤقت")],
    "The value ground (under 500,000) would fit, but the waiver may only be granted before tendering. "
    "The tender has already been announced, so the Head can no longer waive the tender bond under this provision.",
    note="Trap: the value test is met; the timing condition is not.")

add("q05", "en", "modelled",
    "A public authority plans a tender for consultancy services (a feasibility study) and wants bidders exempted from the tender bond. "
    "Which of the following does the Regulation require for that exemption? "
    "(a) approval of the Head; (b) a reasoned recommendation of the Competent Department; (c) approval of the Committee; "
    "(d) approval of the Minister; (e) a pledge from Qatar Development Bank.",
    "list of option letters", ["a", "b"],
    [C("reg", 18, 3, "ويجوز بموافقة الرئيس، بناءً على توصية مسببة من الإدارة المختصة الإعفاء قبل الطرح من تقديم التأمين المؤقت"),
     C("reg", 18, 3, "المناقصات المتعلقة بالخدمات الاستشارية.", item=1)],
    "Consultancy tenders are a listed case for waiving the tender bond. The waiver is by approval of the Head on a reasoned recommendation of the Competent Department, before tendering. "
    "The Committee, the Minister and QDB play no part in this route.")

add("q06", "en", "modelled",
    "After an unexpected breakdown, a government authority contracts by Practice for maintenance services on its cooling plant, value QAR 2,000,000. "
    "No exemption or waiver decision of any kind has been taken. Which bonds must be provided, counting both the bidders' bonds and the winner's bond?",
    BONDS, ["performance bond"],
    [C("law", "8bis", 1, "لا تسري على الممارسة والاتفاق المباشر الأحكام المتعلقة بالتأمين المؤقت المنصوص عليها في هذا القانون."),
     C("law", 13, 1, "كما يجب على صاحب العطاء الذي تمت الترسية عليه أن يقدم تأميناً نهائياً"),
     C("reg", 21, 5, "في المناقصات والمزايدات والممارسات والاتفاق المباشر المتعلقة بما يلي")],
    "Tender-bond rules do not apply to Practice, so no tender bond is due. The performance bond rule still applies; "
    "maintenance services could have been waived under Reg 21(5), but only by a Head decision before tendering, and none was taken.")

add("q07", "ar", "modelled",
    "أعلنت جهة حكومية عن مسابقة لإعداد تصاميم معمارية لمبنى مكتبة عامة، مع جوائز للفائزين. "
    "ما أنواع التأمين التي يجب على المتسابقين أو على الفائز تقديمها؟",
    "قائمة من {التأمين المؤقت، التأمين النهائي}، أو قائمة فارغة إذا لم يلزم أي منهما", [],
    [C("law", 7, 2, "ولا تسري على المسابقة الأحكام المتعلقة بالتأمين المؤقت والنهائي المنصوص عليها في هذا القانون.")],
    "The Law excludes the Competition from both the tender-bond and the performance-bond provisions. No bond is required.")

add("q08", "en", "modelled",
    "A ministry contracts by Direct Agreement with the sole authorised source for proprietary spare parts, value QAR 1,500,000. "
    "No waiver was granted. Must the contractor provide a performance bond?",
    YN, "yes",
    [C("law", "8bis", 1, "لا تسري على الممارسة والاتفاق المباشر الأحكام المتعلقة بالتأمين المؤقت"),
     C("law", 13, 1, "كما يجب على صاحب العطاء الذي تمت الترسية عليه أن يقدم تأميناً نهائياً"),
     C("reg", 67, 1, "ونموذج العقد المزمع إبرامه وقيمة التأمين النهائي", item=2)],
    "Article 8 bis exempts Direct Agreement from the tender bond only. The performance-bond requirement still applies, "
    "and Reg 67 requires the file to state the performance bond value.",
    note="Trap: the exemption in Law 8 bis covers the tender bond, not the performance bond.")

add("q09", "en", "modelled",
    "A national company classified as micro-sized under Minister of Economy and Trade Decision No. 250 of 2018 bids in a public tender whose estimated value is exactly QAR 1,000,000. "
    "No decision of the Head and no other exemption decision has been issued for this tender. Which bonds must the company provide (with its bid, and if it wins)?",
    BONDS, ["tender bond", "performance bond"],
    [C("reg", "108bis", 1, "في المناقصات التي تقل قيمتها عن مليون ريال، تُعفى الشركات متناهية الصغر الوطنية، من تقديم التأمين المؤقت والنهائي."),
     C("law", 13, 1, "يجب أن يُقدم مع كل عطاء تأمين مؤقت")],
    "The automatic exemption for national micro companies applies only to tenders whose value is less than one million riyals. "
    "At exactly 1,000,000 it does not apply, and no other exemption was granted, so both bonds are due.",
    confidence="medium",
    note="Boundary case. 'Value of the tender' is read as the estimated value; the text does not say which value is meant.")

add("q10", "en", "modelled",
    "A company classified as micro-sized under Minister of Economy and Trade Decision No. 250 of 2018 wants to bid in a public tender for stationery with an estimated value of QAR 700,000. "
    "The Head has issued no waiver. Must the company submit a tender bond with its bid?",
    YND, "depends",
    [C("reg", "108bis", 1, "في المناقصات التي تقل قيمتها عن مليون ريال، تُعفى الشركات متناهية الصغر الوطنية، من تقديم التأمين المؤقت والنهائي."),
     C("reg", 18, 1, "يقدم مع كل عطاء تأمين مؤقت")],
    "The exemption under Reg 108 bis(1) covers micro companies that are national, in tenders under one million. "
    "The tender is under one million, so the answer turns on whether the company is national.",
    depends_on="whether the company is a national (Qatari) company",
    by_case={"national": "no", "not national": "yes"})

add("q11", "ar", "modelled",
    "شركة متوسطة الحجم (وفقاً لقرار وزير الاقتصاد والتجارة رقم 250 لسنة 2018) رست عليها مناقصة لتوريد معدات بقيمة 12,000,000 ريال قطري. "
    "يرغب الرئيس في إعفائها جزئياً من تقديم التأمين النهائي. هل يجوز له ذلك؟",
    YND_AR, "depends",
    [C("law", 14, 1, "يجوز بقرار من الرئيس، بناءً على تعهد من بنك قطر للتنمية، إعفاء الشركات الصغيرةوالمتوسطة، كلياً أو جزئياً، من تقديم التأمين المؤقت والنهائي"),
     C("reg", 21, 5, "إذا كانت قيمة العملية تقل عن (500,000) ريال.", item=3)],
    "Law 14 lets the Head exempt small and medium companies, wholly or partly, from the performance bond, but only on a pledge from Qatar Development Bank. "
    "The Reg 21(5) waiver does not help: supply of equipment is not a listed service, the value is above 500,000, and the award stage is after tendering.",
    depends_on="whether Qatar Development Bank has given a pledge for the company",
    by_case={"QDB pledge given": "yes", "no QDB pledge": "no"})

add("q12", "en", "modelled",
    "At bid opening in a public tender, the Committee finds that one bidder did not include the tender bond. "
    "The Committee approves giving that bidder 3 working days to submit it. Is this grace period permitted?",
    YND, "depends",
    [C("reg", 27, 2, "يجوز بموافقة اللجنة في حالة الطرح بنظام المظروفين إعطاء مهلة للمتناقص لتقديم التأمين المؤقت على أن لا تتجاوز المهلة خمسة أيام عمل"),
     C("reg", 18, 2, "ويُستبعد المناقص الذي لا يقدم التأمين المؤقت المطلوب.")],
    "A bidder without the tender bond is excluded, except that in two-envelope tendering the Committee may allow up to five working days to submit it. "
    "Three working days is within that limit, so the answer turns on the submission system.",
    depends_on="the bid submission system (two envelopes, or a single envelope / technical envelope only)",
    by_case={"two-envelope system": "yes", "single-envelope or technical-envelope-only system": "no"})

add("q13", "en", "modelled",
    "In a public tender, the bid validity period is the Regulation's default. A bidder's tender bond has exactly the minimum validity the Regulation requires. "
    "Before deciding, the Committee asks all bidders to extend their bids by the longest extension the Regulation allows. "
    "Assume a Sunday-to-Thursday working week and no public holidays. On the last day of the extended bid validity, is that tender bond still valid?",
    YN, "yes",
    [C("reg", 26, 1, "تكون مدة سريان العطاءات تسعين يوماً من تاريخ انتهاء المدة المًقررة لتقدمها"),
     C("reg", 26, 2, "أن تطلب من مُقدمي العطاءات مدّ سريان صلاحية العطاءات المُقدمة منهم بما لا يتجاوز عشرة أيام عمل"),
     C("reg", 19, 1, "على ألا تقل مدة سريانه عن (120) مائة وعشرين يوماً من التاريخ المحدد لتسليم العطاءات")],
    "Bids are valid 90 days from the close of submission, extendable by at most 10 working days, which is 14 calendar days on a five-day week: 104 days. "
    "The bond must run at least 120 days from the same date, so it still covers the extended bid.")

add("q14", "ar", "modelled",
    "انتهت مدة تقديم العطاءات في مناقصة عامة، ومدة سريان العطاءات هي المدة الافتراضية المنصوص عليها في اللائحة. "
    "مضى 75 يوماً من مدة سريان العطاءات ولم تبتّ اللجنة في المناقصة لأسباب تتعلق بطبيعتها. "
    "ما أقصى عدد من الأيام المتبقية أمام اللجنة للبتّ في المناقصة دون طلب مدّ سريان العطاءات؟",
    "رقم مع الوحدة (أيام تقويمية أو أيام عمل)", {"value": 15, "unit": "days"},
    [C("reg", 29, 2, "يجب على اللجنة البت في المناقصة وإبلاغ الإدارة المختصة والمتناقص خلال مدة الستين يوماً الأولى من سريان العطاء"),
     C("reg", 29, 3, "وجب على اللجنة البت في المناقصة خلال المدة المتبقية لسريان العطاءات"),
     C("reg", 26, 1, "تكون مدة سريان العطاءات تسعين يوماً")],
    "The Committee must decide within the first 60 days of bid validity; if that passes for reasons related to the tender's nature, it must decide within the remaining validity. "
    "Default validity is 90 calendar days, so after 75 days, 15 calendar days remain.")

add("q15", "en", "modelled",
    "A tender is awarded to a contractor from outside the State. The award notification gives it the longer period the Regulation allows such contractors for submitting the performance bond, "
    "and the Competent Department later approves, at its request, the longest extension the Regulation allows. "
    "Counting from the day after notification of the award, what is the latest working day on which the performance bond may be submitted?",
    "number of working days", {"value": 25, "unit": "working days"},
    [C("reg", 22, 1, "ويجوز في العقود التي تُبرم مع متعاقد من خارج الدولة أن يكون تقديم التأمين خلال عشرين يوم عمل تبدأ من اليوم التالي لإخطاره بالترسية"),
     C("reg", 22, 2, "مد المهلة المحددة لتقديم التأمين النهائي في الحالتين المنصوص عليهما في الفقرتين السابقتين، بما لا يجاوز خمسة أيام عمل")],
    "A contractor from outside the State may be given 20 working days from the day after notification. "
    "The extension of up to 5 working days applies to both cases, so the latest is the 25th working day.",
    note="Reg 22(2) refers to 'the two preceding paragraphs', but the text has only one preceding paragraph containing both cases (likely merged by Council of Ministers Decision 11/2022). Read as both cases.")

add("q16", "en", "modelled",
    "A works contract with a 12-month maintenance period reaches provisional handover. The contractor asks the Government Authority to release half of its performance bond now, "
    "as is done with retention money. Under the Regulation, may the authority release half of the performance bond at this point?",
    YN, "no",
    [C("reg", 21, 4, "ويجب الاحتفاظ بكامل التأمين النهائي إلى أن يتم تنفيذ العقد بصفة نهائية، بما في ذلك مدة الضمان أو الصيانة طبقاً لشروط المناقصة."),
     C("reg", 23, 1, "خلال مدة لا تجاوز سبعة أيام عمل بعد إتمام تنفيذ العقد بصفة نهائية، بما في ذلك مدة الضمان أو الصيانة"),
     C("reg", 85, 2, "وتلتزم الإدارة المختصة برد نصف قيمة المبلغ المحجوز")],
    "The full performance bond must be kept until final execution, including the maintenance or warranty period, and is returned only after that. "
    "The half-release at provisional completion applies to retention money under Reg 85, not to the performance bond.",
    note="Trap: confusing the performance bond with retention money.")

add("q17", "en", "modelled",
    "A ministry has a QAR 250,000,000 contract for hospital equipment supply. Earlier approved change orders increased it by QAR 30,000,000 in total, with no decreases. "
    "A new change order would increase it by a further QAR 20,000,000 at the same terms and prices, during the execution period; funds are available, the case is neither urgent nor an emergency, "
    "and every other condition the Regulation sets for change orders is met. Is the Minister's approval required for this change order?",
    YN, "no",
    [C("reg", 81, 1, "بنسبة لا تزيد على (20) عشرين في المائة من قيمة العقد أو مدته، فإذا تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) خمسين مليون ريال وجب الحصول على موافقة الوزير")],
    "Cumulative increases become exactly QAR 50,000,000, which is exactly 20% of the contract value. "
    "Twenty percent is within 'not more than 20%', and the Minister is needed only when total increases exceed 50,000,000, so the Head may approve on the Committee's recommendation without the Minister.",
    confidence="medium",
    note="Double boundary (20% and QAR 50M at once). Assumes the 20% is measured against the original contract value, and that 'total increase' is cumulative over all change orders; the text does not say so explicitly.")

add("q18", "en", "modelled",
    "A QAR 400,000,000 supply contract has had change orders adding QAR 45,000,000. A further increase of QAR 15,000,000 is proposed at the same terms and prices, during execution, "
    "with funds available and the case neither urgent nor an emergency. Is the Minister's approval required for this change order?",
    YN, "yes",
    [C("reg", 81, 1, "فإذا تجاوز مجموع التعديل بالزيادة مبلغ (50,000,000) خمسين مليون ريال وجب الحصول على موافقة الوزير")],
    "Total increases would reach QAR 60,000,000, which is 15% of the contract and within the 20% limit. "
    "Because the total increase exceeds QAR 50,000,000, the Minister's approval is required in addition to the Head's decision on the Committee's recommendation.")

add("q19", "ar", "modelled",
    "عقد توريد أصناف بقيمة 100,000,000 ريال قطري. سبق اعتماد أمر تغييري بالتخفيض بمبلغ 8,000,000 ريال، ثم أمر تغييري بالزيادة بمبلغ 12,000,000 ريال. "
    "تطلب الإدارة المختصة أمراً تغييرياً جديداً بالزيادة بمبلغ 10,000,000 ريال بذات الشروط والأسعار. الحالة ليست عاجلة ولا طارئة. "
    "هل يجوز للرئيس، بناءً على توصية اللجنة، اعتماد هذه الزيادة؟",
    "نعم/لا", "no",
    [C("reg", 81, 5, "ويكون حساب تعديل كميات أو حجم العقود بالزيادة منفصلاً عن التعديل بالتخفيض، ولا يجوز حساب نسبة صافي الأوامر التغييرية أو خصم التعديلات التي تمت بالتخفيض من التي تمت بالزيادة."),
     C("reg", 81, 1, "بنسبة لا تزيد على (20) عشرين في المائة من قيمة العقد أو مدته")],
    "Increases are counted separately from decreases and may not be netted. Increases would total 22,000,000, which is 22% and above the 20% limit; "
    "the 20%+ route in Reg 81(2) is only for urgent or emergency construction, infrastructure and related consultancy contracts.",
    note="Trap: the net change is +14%, which would pass if netting were allowed.")

add("q20", "en", "modelled",
    "A QAR 40,000,000 contract for the supply of IT equipment is needed faster because of an urgent case. The Head, on a reasoned recommendation of the Committee, wants to increase the quantities by 30%. "
    "The Minister and the contractor both agree and funds are available. Is the increase permitted?",
    YN, "no",
    [C("reg", 81, 2, "في الحالات العاجلة أو الطارئة، تعديل كميات أو حجم عقود أعمال البناء والتشييد والبنية التحتية وعقود الخدمات الاستشارية المرتبطة بها، بالزيادة بنسبة تزيد على (20%)"),
     C("reg", 81, 1, "بنسبة لا تزيد على (20) عشرين في المائة من قيمة العقد أو مدته")],
    "The ordinary power is capped at 20%. Increases above 20% are allowed only for building, construction, infrastructure and related consultancy contracts in urgent or emergency cases; "
    "a supply contract does not qualify, whatever approvals are obtained.",
    note="Trap: urgency and all approvals are present, but the contract type is wrong.")

add("q21", "en", "modelled",
    "A QAR 80,000,000 contract for building a school. The Head, on a reasoned recommendation of the Committee, wants to increase its volume by 25% (QAR 20,000,000). "
    "The Minister and the contractor have approved and funds are available. There have been no earlier change orders. Is the increase permitted?",
    YND, "depends",
    [C("reg", 81, 2, "يجوز بقرار من الرئيس، بناء على توصية مسببة من اللجنة، في الحالات العاجلة أو الطارئة، تعديل كميات أو حجم عقود أعمال البناء والتشييد والبنية التحتية"),
     C("reg", 81, 2, "بشرط موافقة الوزير، والمتعاقد، وتوفر الاعتماد المالي")],
    "A 25% increase exceeds the ordinary 20% limit. For a building contract it is allowed only in an urgent or emergency case, with the Minister's and contractor's approval and funds, all of which are present.",
    depends_on="whether the case is urgent or an emergency",
    by_case={"urgent or emergency case": "yes", "neither urgent nor emergency": "no"})

add("q22", "en", "modelled",
    "A QAR 10,000,000 security-guard services contract is to be reduced by 30% because one site has closed. The Committee has issued a reasoned recommendation. "
    "Is the contractor's consent required?",
    YN, "yes",
    [C("reg", 81, 3, "كما يجوز للجهة الحكومية، بناء على توصية مسببة من اللجنة، وبموافقة المتعاقد، تعديل كميات أو حجم العقود المبرمة بالتخفيض بنسبة تزيد على (20) عشرين في المائة")],
    "Decreases of up to 20% fall under the ordinary power without the contractor's consent. A decrease above 20% requires a reasoned Committee recommendation and the contractor's consent.")

add("q23", "en", "modelled",
    "A QAR 6,000,000 contract for a building's electrical works has entered its warranty period. The Government Authority wants to increase the quantity of one light-fitting item, "
    "at the same prices, by an amount equal to 5% of the contract value. Which of the following does the Regulation require? "
    "(a) a decision of the Head; (b) a reasoned recommendation of the Committee; (c) the contractor's consent; (d) the Minister's approval; (e) that the case be urgent or an emergency.",
    "list of option letters", ["a", "b", "c"],
    [C("reg", 81, 1, "أن يكون التعديل أثناء مدة تنفيذ الأعمال وقبل بدء فترة الصيانة أو الضمان، واستثناءً من ذلك يجوز للرئيس بناءً على توصية مسببة من اللجنة وبموافقة المتعاقد التعديل أثناء فترة الصيانة أو الضمان.", item=3)],
    "Variations must normally be made before the maintenance or warranty period starts. As an exception, the Head may vary during that period on a reasoned Committee recommendation with the contractor's consent. "
    "The amount is far below QAR 50M and 20%, so neither the Minister nor urgency is required.")

add("q24", "en", "modelled",
    "A supply contract has a total value of QAR 6,000,000. The contract sets a delay fine of 0.1% of the contract value per day. The items are interdependent, so the delayed part prevents use of the rest. "
    "The Government Authority granted an additional period, and delivery was completed 150 days late. What is the largest total delay fine that may be imposed?",
    QAR, 600000,
    [C("reg", 80, 1, "غرامة عن كل يوم أو جزء من اليوم، بما لا يجاوز (10%) عشرة في المائة من القيمة الإجمالية للعقد.", item=1)],
    "At 0.1% per day, 150 days gives 15% (900,000), but the fine may not exceed 10% of the total contract value. "
    "Because the items are interdependent, the cap is computed on the whole contract: 600,000.")

add("q25", "ar", "modelled",
    "عقد توريد وتركيب أجهزة بقيمة إجمالية 8,000,000 ريال قطري. تأخر المتعاقد تأخيراً طويلاً في توريد جزء من العقد قيمته 2,000,000 ريال، ومنحته الجهة الحكومية مهلة إضافية. "
    "ما الحد الأقصى لمجموع غرامة التأخير التي يجوز توقيعها؟",
    "رقم بالريال، أو «يتوقف على <الواقعة>» مع بيان الإجابة في كل حالة", "depends",
    [C("reg", 80, 1, "غرامة عن كل يوم أو جزء من اليوم، بما لا يجاوز (10%) عشرة في المائة من القيمة الإجمالية للعقد.", item=1),
     C("reg", 80, 1, "وبحد أقصى (10%) عشرة في المائة من قيمة الأصناف أو مقاولات الأعمال أو الخدمات التي تأخر المتعاقد في توريدها أو تنفيذها، وذلك إذا قدرت الجهة الحكومية عدم ارتباط الأصناف", item=2)],
    "The cap is 10% of the total contract value, unless the Government Authority finds the items not linked and the delayed part does not prevent use of the rest; then the cap is 10% of the delayed part. "
    "That gives 800,000 or 200,000.",
    depends_on="whether the Government Authority finds that the delayed part is not linked to the rest and does not prevent use of the rest",
    by_case={"separable (not linked, rest usable)": 200000, "not separable": 800000})

add("q26", "en", "modelled",
    "A works contract worth QAR 10,000,000 sets a delay fine of QAR 5,000 per day. The works are interdependent, so the delayed part prevents use of the rest. "
    "Completion was 6 days and 4 hours late. What total delay fine is due?",
    QAR, 35000,
    [C("reg", 80, 1, "غرامة عن كل يوم أو جزء من اليوم", item=1)],
    "Item 1 imposes the fine for each day or part of a day, so 6 days and 4 hours counts as 7 days. "
    "7 x 5,000 = 35,000, well under the 10% cap of 1,000,000.",
    confidence="medium",
    note="Item 1 says 'each day or part of a day'; item 2 says only 'each day of delay'. Medium because how hours are measured in practice is not stated.")

add("q27", "en", "modelled",
    "A contractor completed works 20 days late. The Competent Department reports that the delay caused no damage. The contractor asks to be exempted from the whole fine on that ground. "
    "Which of the following does the Law require for this exemption? (a) a decision of the Head; (b) a reasoned recommendation of the Committee; (c) the opinion of the Competent Department; "
    "(d) the Minister's approval; (e) proof that the delay was due to reasons beyond the contractor's control.",
    "list of option letters", ["a", "b", "c"],
    [C("law", 21, 3, "وللرئيس، بناءً على توصية مسببة من اللجنة، وبعد استطلاع رأي الإدارة المختصة، إعفاء المتعاقد من الغرامة إذا لم ينتج عن التأخير ضرر."),
     C("reg", 80, 2, "وفي جميع الأحوال، يكون توقيع الغرامة دون تنبيه أو إنذار أو إثبات وقوع ضرر.")],
    "Law 21(3) lets the Head exempt the contractor when the delay caused no damage, on a reasoned Committee recommendation after consulting the Competent Department. "
    "Reasons beyond the contractor's control are a separate ground (Law 21(2)). The rule that fines need no proof of damage (Reg 80(2)) governs imposing a fine, not this exemption.",
    note="Two provisions read together: Reg 80(2) does not block the Law 21(3) exemption.")

add("q28", "en", "modelled",
    "A supplier is notified that items worth QAR 400,000 have been rejected. It removes them on the 50th day after notification. "
    "What storage charges is it liable for under the Regulation?",
    QAR, 120000,
    [C("reg", 78, 1, "يجب على المتعاقد سحب الأصناف المرفوضة خلال مدة أقصاها خمسة عشر يوماً من تاريخ إخطاره بالرفض، وفي حالة تأخره يلتزم بدفع مصروفات تخزين بواقع (1%) واحد في المائة من قيمة الأصناف عن كل يوم تأخير وبحد أقصى ثلاثين يوماً.")],
    "The supplier had 15 days, so it was 35 days late. The charge is 1% of the items' value per day, up to 30 days: 30% of 400,000, which is 120,000.")

add("q29", "ar", "modelled",
    "أُخطر متعاقد برفض أصناف قيمتها 200,000 ريال قطري. سحب الأصناف في اليوم العشرين من تاريخ إخطاره (باعتبار اليوم التالي للإخطار هو اليوم الأول)، "
    "وكان من بين هذه الأيام العشرين أربعة عشر يوم عمل فقط. ما مقدار مصروفات التخزين المستحقة عليه؟",
    "رقم بالريال", 10000,
    [C("reg", 78, 1, "خلال مدة أقصاها خمسة عشر يوماً من تاريخ إخطاره بالرفض"),
     C("reg", 78, 1, "بواقع (1%) واحد في المائة من قيمة الأصناف عن كل يوم تأخير")],
    "The 15-day period is in calendar days; the Regulation says 'working days' explicitly where it means them. "
    "Removal on calendar day 20 is 5 days late: 5 x 1% x 200,000 = 10,000.",
    note="Trap: counting working days (14 < 15) gives zero.")

add("q30", "ar", "modelled",
    "تُعدّ جهة حكومية لطرح مناقصة عامة معقدة لأعمال إنشائية، وترغب الإدارة المختصة في أن ينص الإعلان على مدة سريان للعطاءات قدرها 150 يوماً من تاريخ انتهاء مدة تقديمها. "
    "هل يجوز ذلك وفقاً للقانون واللائحة؟",
    "نعم/لا", "no",
    [C("reg", 26, 1, "تكون مدة سريان العطاءات تسعين يوماً من تاريخ انتهاء المدة المًقررة لتقدمها، ويجوز للإدارة المختصة تخفيض هذه المدة بالنسبة للمناقصات المتعلقة بتوريد الأصناف أو المواد الخاضعة للتداول في البورصات العالمية."),
     C("law", 11, 1, "تبقى العطاءات المقدمة سارية المفعول للمدة المحددة بالإعلان عن المناقصة"),
     C("reg", 25, 1, "مدة سريان العطاء.", item=10)],
    "Reg 26 fixes bid validity at 90 days and allows only a reduction, for exchange-traded goods; a longer validity can come only from a Committee request of up to 10 working days. "
    "On that reading, an announced validity of 150 days is not allowed.",
    confidence="low",
    note="Law 11 refers to 'the period specified in the tender announcement' and Reg 25 item 10 requires the announcement to state the validity period, which could be read as leaving the length to the announcement. Reg 26 reads as fixing it. Genuinely ambiguous.")

# ---------------------------------------------------------------- outside
add("q31", "en", "outside",
    "A ministry's Tenders and Auctions Committee has 7 members. At a meeting, 4 members attend, including the chairman, together with the State Audit Bureau's representative. "
    "The Department's representative was duly notified but is absent. Is the meeting validly constituted?",
    YN, "no",
    [C("law", 9, 3, "ويُشترط لصحة اجتماعات اللجنة حضور ممثل عن كل من ديوان المحاسبة والإدارة، بصفة عضو مراقب."),
     C("reg", 13, 1, "ويشترط لصحة اجتماعات اللجنة حضور أغلبية أعضائها والعضوين المراقبين")],
    "Four of seven is a majority, but a valid meeting also requires both observer members: the State Audit Bureau and the Department. One is absent, so the meeting is not valid.")

add("q32", "ar", "outside",
    "لجنة مناقصات ومزايدات مكوّنة من سبعة أعضاء. حضر الاجتماعَ ستةٌ منهم إضافة إلى العضوين المراقبين. "
    "انقسمت أصوات الأعضاء الحاضرين على توصية بالترسية على أقل العطاءات سعراً ثلاثة مقابل ثلاثة، وكان رئيس الاجتماع من المؤيدين. هل تصدر التوصية؟",
    "نعم/لا", "yes",
    [C("reg", 13, 6, "وتصدر اللجنة توصياتها بأغلبية أصوات الأعضاء الحاضرين، وفي حالة تساوي الأصوات يرجح الجانب الذي منه رئيس الاجتماع.")],
    "The meeting is quorate (a majority plus both observers). Recommendations pass by majority of members present, and a tie is decided by the side the meeting chair is on.")

add("q33", "en", "outside",
    "In a public tender, the Committee considers the two lowest bids unrealistically low and wants to recommend, with reasons, awarding directly to a higher-priced bid. "
    "Five members attend, and quorum and observers are satisfied. Four vote in favour and one against. May the Committee issue that recommendation?",
    YN, "no",
    [C("reg", 47, 2, "ويجوز للجنة، بإجماع آراء أعضائها الحاضرين، أن توصي بإرساء المناقصة على العطاء الأعلى في السعر مباشرة، بموجب توصية مسببة")],
    "Awarding directly to a higher-priced bid on the ground of unrealistically low prices requires unanimity of the members present. A 4-1 vote is not unanimous.")

add("q34", "en", "outside",
    "A bid form states a total price of QAR 2,000,000. Arithmetic checking of the item prices gives a correct total of QAR 2,100,000. "
    "(i) Which total price is relied upon? (ii) Must the bid be excluded unless the Committee unanimously decides to accept it?",
    "object {\"price_qar\": number, \"must_exclude\": yes/no}", {"price_qar": 2000000, "must_exclude": "no"},
    [C("reg", 49, 2, "يكون الاعتداد في هذه الحالة بالسعر الإجمالي الأقل. فإذا تجاوز الخطأ الحسابي (5%) خمسة في المائة من قيمة السعر الإجمالي الوارد بنموذج العطاء، وجب استبعاد العطاء")],
    "When the form total and the correct total differ, the lower total is relied upon: 2,000,000. "
    "The error is 100,000, exactly 5% of the form total; exclusion is mandatory only when it exceeds 5%.",
    note="Boundary case at exactly 5%.")

add("q35", "en", "outside",
    "The award decision in a public tender is announced on the Unified Website of State Procurement on Sunday 7 March 2027. "
    "Working days are Sunday to Thursday and there are no public holidays in the period. What is the last day on which a bidder may file a grievance against the award decision?",
    "date YYYY-MM-DD", "2027-03-14",
    [C("law", "17bis", 1, "لكل صاحب عطاء الحق في التظلم من قرار الترسية، أمام لجنة فض المنازعات، خلال خمسة أيام عمل من اليوم التالي لتاريخ إعلان قرار الترسية على الموقع الإلكتروني الموحد لمشتريات الدولة.")],
    "The grievance goes to the Disputes Settlement Committee within five working days counted from the day after the announcement. "
    "Days 1 to 5 are Mon 8, Tue 9, Wed 10, Thu 11 and Sun 14 March, so the last day is 14 March 2027.",
    confidence="medium",
    note="Assumes the day after the announcement is the first counted day. If it were excluded, the answer would be 2027-03-15.")

add("q36", "ar", "outside",
    "أُعلن عن مناقصة عامة على الموقع الإلكتروني الموحد لمشتريات الدولة، وحُددت مدة تقديم العطاءات بخمسة عشر يوم عمل من تاريخ الإعلان. "
    "بعد الإعلان بيومين، رأت اللجنة أن المصلحة العامة تقتضي تقصير المدة إلى عشرة أيام عمل. هل يجوز للجنة ذلك؟",
    "نعم/لا", "no",
    [C("reg", 29, 1, "بألاّ تقل عن خمسة عشر يوم عمل من تاريخ الإعلان، ويجوز للجنة تقصير هذه المدة قبل الطرح، إذا اقتضت المصلحة العامة ذلك.")],
    "The minimum bid period is 15 working days from the announcement. The Committee may shorten it for the public interest, but only before tendering, which has already happened.")

add("q37", "en", "outside",
    "A government authority contracts by Practice in an urgent case. What is the minimum number of companies the Committee must invite?",
    "number (companies)", 3,
    [C("reg", 64, 2, "وفي جميع الأحوال، يجب ألا يقل عدد المدعوين للممارسة عن ثلاث شركات."),
     C("law", 6, 1, "للاختيار من بين ثلاثة على الأقل من الموردين أو المقاولين أو مقدمي الخدمات")],
    "The Regulation requires at least three companies to be invited to a Practice, matching the Law's 'at least three' suppliers, contractors or service providers.")

add("q38", "en", "outside",
    "A government authority needs repairs that meet the Law's definition of an urgent case and cannot wait for tender or practice procedures. "
    "The Committee unanimously gives a reasoned recommendation to contract by Direct Agreement on the urgent-case ground. "
    "May the Head decide to contract by Direct Agreement on this ground?",
    YND, "depends",
    [C("reg", 66, 2, "ويجب عند التعاقد بالاتفاق المباشر في الحالات العاجلة، أن تُصدر اللجنة توصيتها بإجماع آراء أعضائها الحاضرين."),
     C("reg", 66, 3, "وفي جميع الأحوال، يُشترط ألا تكون الجهة الحكومية قد تسببت في توفر الحالة العاجلة.")],
    "Direct Agreement in an urgent case needs a Head decision on a reasoned, unanimous Committee recommendation, and both are present. "
    "It also requires that the authority did not itself cause the urgent case, which the facts do not state.",
    depends_on="whether the Government Authority itself caused the urgent case",
    by_case={"authority did not cause it": "yes", "authority caused it": "no"})

add("q39", "en", "outside",
    "A public tender was announced and bids were submitted; all bids exceed the estimated value. The Committee proposes to convert the same procedure into a Direct Agreement with the lowest bidder. "
    "Is this conversion permitted?",
    YN, "no",
    [C("law", 2, 2, "ولا يجوز بعد الإعلان عن المناقصة والتقدم بالعطاءات، تحويلها إلى ممارسة أو اتفاق مباشر.")],
    "Once a tender has been announced and bids submitted, it may not be converted into a Practice or a Direct Agreement. "
    "The Committee's options lie elsewhere (negotiation under Law 16, or cancellation under Law 17).")

add("q40", "en", "outside",
    "During a running infrastructure contract, new works not in the contract become necessary, and having the same contractor do them is essential to the safety of the works already executed. "
    "The authority wants to contract for them by Direct Agreement with that contractor. Which of the following are required? "
    "(a) a decision of the Head; (b) a reasoned recommendation of the Committee; (c) the Minister's approval; (d) the approval of the Prime Minister (Chairman of the Council of Ministers); (e) a pledge from Qatar Development Bank.",
    "list of option letters", ["a", "b", "c"],
    [C("reg", 66, 1, "يكون التعاقد بطريق الاتفاق المباشر، بقرار من الرئيس، بناءً على توصية مسببة من اللجنة، في الحالات التالية"),
     C("reg", 66, 1, "إذا كان تنفيذ الأعمال الجديدة من قبل ذات المتعاقد أمراً جوهرياً لضمان سلامة الأعمال المُنفذة محل العقد، بشرط موافقة الوزير في هذه الحالة.", item=8)],
    "Direct Agreement is by a Head decision on a reasoned Committee recommendation. The case of new works in construction or infrastructure contracts also requires the Minister's approval.")

add("q41", "ar", "outside",
    "قرر الرئيس، بناءً على توصية اللجنة، مصادرة التأمين المؤقت لصاحب عطاء منسحب. تظلم صاحب العطاء من القرار إلى الرئيس في يوم العمل الخامس التالي لإبلاغه به، "
    "ولم يردّ الرئيس على التظلم خلال سبعة أيام عمل من تاريخ تقديمه. ما حكم التظلم؟",
    "واحد من {مقبول ضمنياً، مرفوض ضمنياً، لا يزال قيد النظر}", "مرفوض ضمنياً",
    [C("reg", 52, 1, "أن يتظلم من هذا القرار إلى الرئيس خلال سبعة أيام عمل من تاريخ إبلاغه به"),
     C("reg", 52, 1, "ويعتبر عدم الرد خلال هذه المدة بمثابة رفض ضمني للتظلم")],
    "The grievance was filed in time (within seven working days of notice). If the Head does not answer within seven working days of filing, the grievance is deemed implicitly rejected.")

add("q42", "en", "outside",
    "The Head objected to a Committee recommendation within the allowed period and the papers went back to the Committee, which re-submitted within 3 working days, insisting on its recommendation. "
    "Within what period must the Head now approve it?",
    "number with unit ('days' or 'working days')", {"value": 10, "unit": "days"},
    [C("reg", 17, 2, "وإذا أصرت اللجنة على توصيتها، وجب على الرئيس اعتماد توصية اللجنة خلال عشرة أيام")],
    "If the Committee insists, the Head must approve within ten days. The text says 'days', not 'working days', even though the same article uses working days for the other two periods.",
    confidence="medium",
    note="Possibly a drafting slip: the 20-day and 3-day periods in the same article are working days, this one is not.")

add("q43", "en", "outside",
    "A public tender for medical consumables received bids, all at prices the Committee found unacceptable. The need is urgent and leaves no time for another tender, and the tender is cancelled. "
    "May the Head, on the Committee's reasoned recommendation, now contract for the same items by Practice?",
    YN, "yes",
    [C("reg", 63, 1, "وكذلك الأصناف أو مقاولات الأعمال أو الخدمات التي تم طرحها في مناقصات ولم تقدم عنها عطاءات، أو التي قدمت عنها عطاءات بأسعار غير مقبولة، وكانت هناك حاجة عاجلة إليها لا تسمح بإعادة طرحها في مناقصة أخرى."),
     C("law", 2, 2, "ولا يجوز بعد الإعلان عن المناقصة والتقدم بالعطاءات، تحويلها إلى ممارسة أو اتفاق مباشر.")],
    "Reg 63 expressly permits Practice for items that were tendered and drew only unacceptable prices, when an urgent need does not allow re-tendering. "
    "Law 2(2) forbids converting the announced tender itself; here the tender was cancelled and a new Practice is opened.",
    confidence="medium",
    note="Two provisions read together. There is tension between Law 2(2) (no conversion to Practice after bids) and Reg 63; the key reads Reg 63 as a fresh procedure after cancellation.")


# ---------------------------------------------------------------- checks
def para_text(key, p):
    a = ART[key]
    par = a["paras"][p - 1]
    return par


errors = []
for q, k in Q:
    for c in k["citations"]:
        key = ("law-" if c["instrument"] == "law" else "reg-") + c["article"]
        if key not in ART:
            errors.append((q["id"], key, "no article")); continue
        par = para_text(key, c["paragraph"])
        hay = [par["ar"]] + [it["ar"] for it in par["items"]] + [d["ar"] for d in par["defs"]]
        if "item" in c:
            hay = [it["ar"] for it in par["items"] if it["n"] == c["item"]]
        if not any(c["arabic_quote"] in h for h in hay):
            errors.append((q["id"], key, c["paragraph"], c.get("item"), c["arabic_quote"][:50]))
    if (k["depends_on"] is None) != (k["answers_by_case"] is None):
        errors.append((q["id"], "depends mismatch"))
if errors:
    for e in errors: print("ERR", e)
    sys.exit(1)

ids = [q["id"] for q, _ in Q]
assert len(ids) == len(set(ids))
os.makedirs(BENCH, exist_ok=True)
with open(os.path.join(BENCH, "questions.jsonl"), "w") as f:
    for q, _ in Q:
        f.write(json.dumps(q, ensure_ascii=False) + "\n")
with open(os.path.join(BENCH, "key.jsonl"), "w") as f:
    for _, k in Q:
        f.write(json.dumps(k, ensure_ascii=False) + "\n")

from collections import Counter
print(len(Q), Counter(q["area"] for q, _ in Q), Counter(q["lang"] for q, _ in Q),
      Counter((q["area"], k["depends_on"] is not None) for q, k in Q),
      Counter(k["confidence"] for _, k in Q))
