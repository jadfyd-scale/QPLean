# Encoding norms

This guide is for whoever turns an article of the Law or the Regulation into norms: a person
or an agent. One file per article, `law/norms/<doc>-<NNN>.json` (for example `reg-081.json`,
`law-017bis.json`). The worked example is `reg-018.json`. Read it first.

## What a norm is

A norm is **one command** of the law: someone must, may or must not do something, or a term
or a period is fixed. Each norm records:

- who it addresses;
- the operative words;
- its conditions;
- the acts it requires of others (recommendation, approval, decision);
- its periods and amounts;
- how it relates to other norms.

One sentence can hold several norms. Reg Art. 18 ¶1 holds two: the bidder must lodge a bond,
and the Competent Department fixes its value. Split them.

**The Arabic is the law.** Read the Arabic and quote the Arabic. Use the English only as a
gloss. Where they differ, follow the Arabic and say so in `note`.

## Tools

```sh
python3 pipeline/show.py reg-81            # the article, provision by provision, with labels
python3 pipeline/check_norms.py reg-081    # validate your file (quotes, markers, coverage)
```

## The file

```json
{
  "article": "reg-81",
  "encoder": "who you are, and 'first pass'",
  "norms": [ { ...norm... } ]
}
```

A norm:

| field | required | what |
|---|---|---|
| `id` | yes | `<article>.<n>`, numbered 1, 2, … in text order: `reg-81.1` |
| `at` | yes | the provision its operative words are in: `¶2` (paragraph 2), `¶1.3` (item 3 of paragraph 1) |
| `kind` | yes | see Kinds |
| `actor` | yes | see Actors |
| `statement` | yes | the norm in plain English, one or two sentences, complete enough to stand alone |
| `quote` | yes | the operative words, verbatim Arabic, **including the modal verb** (يجوز، يجب، لا يجوز، يلتزم…) when there is one |
| `conditions` | no | list of `{"quote": …, "at": …}`: each condition the norm attaches |
| `conditions_logic` | no | `"all"` (default: every condition must hold, as in الضوابط التالية) or `"any"` (one is enough, as in في الحالات الآتية) |
| `steps` | no | list of `{"kind", "by", "reasoned", "quote"}`: the acts the norm requires |
| `periods` | no | list of `{"n", "unit", "bound", "from", "quote"}` |
| `amounts` | no | list of `{"value", "unit", "bound", "of", "quote"}` |
| `edges` | no | list of `{"kind", "target", "quote"}`: relations to other norms or articles |
| `votes` | no | list of `{"what", "rule", "of", "chair_casts", "quote"}`: a quorum or decision rule |
| `note` | no | a reading choice, an ambiguity, an Arabic/English difference |
| `occurrence` | no | in any quote object: which occurrence, if the words appear more than once in that provision |

Every `quote` must be words of the provision named by its `at` (default: the norm's `at`),
in order and contiguous. Punctuation and diacritics are ignored when matching, so you need not
copy commas exactly. Words must be complete; don't cut a word in half. The checker tells you if
a quote is not found.

## Kinds

| kind | use for | typical words |
|---|---|---|
| `duty` | someone must act | يجب، يلتزم، يتعين، a present-tense command (يُقدم، تُخطر) |
| `prohibition` | someone must not act | لا يجوز، يحظر |
| `permission` | a **private party** may act | يجوز للمناقص… |
| `power` | an **authority** may decide or act, or is competent to | يجوز للرئيس…، للرئيس…، تختص اللجنة… |
| `definition` | a term's meaning, or a period, amount or method fixed by the text itself | تكون مدة سريان العطاءات تسعين يوماً |
| `scope` | what the law or a provision applies to, or does not | تسري أحكام…، يُستثنى من نطاق… |
| `exemption` | a class is relieved of a duty by the text itself, with no one deciding | تُعفى الشركات الصغيرة… |
| `penalty` | the consequence of a breach: exclusion, forfeiture, a fine, a ban | يُستبعد…، يُصادر التأمين…، غرامة |
| `gate` | a condition on whether another provision operates at all | لا تسري أحكام … إلا إذا… |
| `saving` | another rule is expressly left unaffected | لا يخل ذلك بـ… |
| `liability` | who answers for a loss, a defect, a debt or compensation | يكون مسؤولاً، يتحمل، يلتزم بالتعويض، بطريق التضامن |

Choices that come up:
- **Power or exemption?** If an authority must decide to relieve someone, it is a `power` (the
  Head *may* waive the bond). If the text relieves a class directly, it is an `exemption`.
- **Duty or power?** If the authority must act and only the details are left to it, it is a
  `duty` (the Competent Department *fixes* the bond's value, up to 5%). If it may choose not to
  act at all, it is a `power`.
- **Definition or duty?** "The bid validity period is ninety days" fixes a period. That is a
  `definition`, actor `instrument`.
- **Liability or duty?** "The contractor is liable for any defect" assigns who bears a loss:
  `liability`. "The contractor must repair the defect" commands an act: `duty`. A sentence often
  holds both; split them.
- **Issuance articles** (`lawiss-*`, `regiss-*`): "the attached law applies" is `scope`; "any
  provision contrary to it is repealed" is `scope` (what no longer applies), with a `notwithstanding`
  edge only if the text says so; "the competent authorities shall implement it" is a `duty`;
  "published in the Official Gazette, in force from …" is a `definition` (when it takes effect).

## Actors

`head` (الرئيس), `committee` (اللجنة), `committeeChair`, `committeeSecretary` (أمين سر اللجنة),
`minister` (الوزير), `ministry`, `department` (الإدارة: the Ministry's procurement department),
`govBody` (الجهة الحكومية), `competentDept` (الإدارة المختصة), `requestingDept` (الإدارة الطالبة),
`councilOfMinisters`, `primeMinister`, `bidder` (المناقص، مقدم العطاء، صاحب العطاء، المتناقص),
`contractor` (المتعاقد), `instrument` (the provision itself: definitions, periods that simply run).
Anyone else: `{"other": "Grievances Committee"}`.

The actor is the party the norm governs. For a duty, the one who must act. For a permission or
power, the one who may act. For a penalty, the one penalised. Where the text is passive and
names no one ("تُحدد قيمته"), take the actor from the article or the context, and say so in
`note`.

## Steps

`proposal` (اقتراح), `request` (طلب), `recommendation` (توصية), `coordination` (بالتنسيق مع),
`consultation` (بعد أخذ رأي), `approval` (موافقة / اعتماد by an authority), `decision` (بقرار
من), `consent` (موافقة of a contracting party, such as the contractor), `notification` (إخطار).
Set `reasoned: true` when the text says مسببة / مسبب. List the steps in the order they happen:
recommendation first, approval last.

## Periods and amounts

- `unit`: `workingDays` (يوم عمل), `days`, `weeks`, `months`, `years`, `hours`. Never turn
  working days into days.
- `bound`: `within`, `atLeast` (لا تقل عن), `atMost` (لا تجاوز، لا تزيد على، على الأكثر),
  `exactly`, `lessThan` (تقل عن), `moreThan` (تزيد على، تجاوز).
- `from`: the event the period runs from, in English ("the day after notification of award").
- `amounts.unit`: `qar`, `percent`, `count`. `of`: what it is an amount or percentage of.
- Record each figure the norm turns on: 120 days, 5%, QAR 500,000.
- **No figure.** When the text sets a time or a sum but gives no number («فور الانتهاء»، «في
  أقرب وقت»، «المدة التي تحددها اللجنة»، «قيمة الأضرار»), use `"bound": "unstated"` and leave out
  `n` (or `value`). Give `unit` only if the text states one; otherwise leave it out too.
- **No start.** When the text names no event a period runs from, leave `from` out and say so in
  `note`. Don't supply one from the context unless the context fixes it.

## Votes

For a quorum («يشترط لصحة اجتماعات اللجنة حضور أغلبية أعضائها») or a decision rule («تصدر اللجنة
توصياتها بأغلبية أصوات الأعضاء الحاضرين»):

- `what`: `quorum` or `decision`;
- `rule`: `majority`, `absoluteMajority`, `twoThirds`, `unanimity`;
- `of`: `present` (الأعضاء الحاضرين) or `members` (all members, أعضائها);
- `chair_casts`: `true` when, on a tie, the chair's side prevails («يرجح الجانب الذي منه الرئيس»).

Put the vote on the norm that it governs (the quorum is a `gate`; the decision rule sits on the
Committee's power or duty to recommend). Quote the words of the rule.

## Edges

| kind | words | meaning |
|---|---|---|
| `exception` | استثناءً من، واستثناءً من ذلك | this norm is an exception to the target |
| `subjectTo` | مع مراعاة | this norm yields to the target |
| `withoutPrejudice` | مع عدم الإخلال بـ | the target stands alongside this norm |
| `notwithstanding` | بالرغم من، على الرغم من | this norm overrides the target |
| `unless` | ما لم | the target, where it applies, displaces this norm |
| `refers` | وفقاً لـ، المنصوص عليها في، المشار إليها، في هذه الحالة | this norm takes something from the target |

`target` is one of:
- a norm id (`reg-18.1`), when the target is a norm you are encoding or already encoded;
- an article key (`reg-69`, `law-12`), when the text names a whole article («المادة السابقة»،
  «حكم المادة (32)») or the article is not encoded yet. Where the text means one provision of an
  encoded article, name that norm instead;
- `"words"`, when it names something that is not a provision ("the validity of the bid", "the
  context").

In Lean, an edge to a norm becomes a `Link` declaration named `e_<source>_<kind>_<target>`,
defined after both norms. Edges to articles and to `words` stay on the norm (`Norm.edges`).
Nothing changes in the JSON.

Put the edge on the norm whose words state it, and quote those words. An edge can also be
functional: an exemption whose text has no استثناء word is still an exception to the duty it
relieves. Quote the words that relieve, and say so in `note`.

## What the checker enforces

1. **Every quote is verbatim** in its provision.
2. **Every modal verb and override phrase is accounted for.** Each يجوز، جاز، يجب، وجب، يتعين،
   يلتزم، لا يجوز، يحظر, and each استثناءً من، مع مراعاة، مع عدم الإخلال، بالرغم، ما لم, must fall
   inside one of two things:
   - the `quote` of a norm of a fitting kind (يجوز → permission, power, exemption, scope, gate,
     penalty, definition; لا يجوز and يجب ألا → prohibition, exemption, gate; يجب → duty,
     penalty, gate, definition, liability);
   - the `quote` of an edge of the matching kind.

   So quote the modal verb, and give each override phrase its edge.
3. **Every provision is quoted** by at least one norm (any quote counts: operative words,
   conditions, steps, periods, amounts, edges). An item of a list is usually a condition of
   the norm in the paragraph above it.

These checks make you look at every command. They don't make an encoding right: a second
reader will judge each norm on its kind, statement, conditions and edges.

## Reviewing (second reading)

A reviewer, who did not encode the article, reads the full article in Arabic and judges each
norm on four fields. Reviews go in `law/reviews/<file>.json`:

```json
{"file": "reg-081.json", "reviewer": "…", "norms": [
  {"id": "reg-81.1", "kind": "right|wrong", "statement": "right|wrong", "conditions": "right|wrong",
   "edges": "right|wrong", "comment": "what is wrong and what it should be"}],
 "missing": ["commands in the article that no norm captures"]}
```

A norm agrees only if all four fields are right. The reviewer also lists any command the
encoding missed.
