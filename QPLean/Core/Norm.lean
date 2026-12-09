import QPLean.Core.Text

/-!
# QPLean.Core.Norm: what each provision commands

A norm is one command of the law: who must, may or must not do what, on what conditions, by
whose decision, within what time, and how it yields to or overrides other provisions. This is
the layer `lean-canadian-law` calls the rules layer (its unit F6). We take its typed form and add
what Qatari procurement law turns on.

* **Kind.** Canada's seven kinds (duty, prohibition, permission, power, definition, penalty,
  exemption), plus `scope`, `gate` and `saving`. Its pilot report asked for the last two. And
  `liability`, which the pilot's encoders asked for: who answers for a loss or a defect.
* **Actor**, from a closed list that follows Article 1 of the Law and of the Regulation.
* **Procedure.** The chain of acts the norm requires: a reasoned recommendation of the
  Committee, the approval of the Minister, a decision of the Head. Most of this law is such
  chains.
* **Periods and amounts**, with their units: working days or days, riyals or percent.
* **Edges** to other provisions, typed by the words that create them: استثناءً من (exception),
  مع مراعاة (subject to), مع عدم الإخلال (without prejudice), بالرغم من (notwithstanding),
  ما لم (unless). An edge to another norm is a `Link`: its own declaration, naming both norms
  (`def e_reg_21_6_exception_reg_21_2 : Link := ⟨n_reg_21_6, .exception, n_reg_21_2, …⟩`), so
  it depends on the two norms in Lean's own dependency graph and cannot be retargeted by
  renumbering. An edge to a whole article, or to words that name no provision, stays on the
  norm whose words state it (`Norm.edges`).

**Quotes are spans, not strings.** A norm does not carry a quotation. It carries spans: word
ranges of a provision's Arabic text, naming the provision's declaration (`⟨p_reg_81_1, 12, 4⟩`).
What a norm quotes is the text itself, so a quote cannot drift from the law, and the norm
depends on the provisions it quotes. The kernel checks that every span lies inside its provision, and inside the
norm's own article.

**Completeness is checked against the text.** Every modal verb (يجوز، يجب، لا يجوز…) and every
override phrase in an encoded article must fall inside a norm, or an edge, of a matching kind
(`markerFaults`). Every provision of an encoded article must be quoted by some norm
(`coverageFaults`). An encoder cannot skip a sentence that commands something without the
build saying so.
-/

namespace QP

inductive Kind where
  | duty         -- must: يجب، يلتزم، يتعين
  | prohibition  -- must not: لا يجوز، يحظر
  | permission   -- a private party may (a bidder may withdraw its bid)
  | power        -- an authority may, or is competent to (the Head may cancel; تختص اللجنة)
  | definition   -- what a term means, or how an amount or period is fixed
  | scope        -- what the law or a provision applies to, or does not
  | exemption    -- a class is relieved of a duty (micro companies need not lodge a bond)
  | penalty      -- the consequence of a breach: exclusion, forfeiture, a fine, a ban
  | gate         -- a condition on whether another provision operates at all
  | saving       -- another rule is left unaffected
  | liability    -- who answers for a loss, a defect or a debt: يكون مسؤولاً، يتحمل
  deriving DecidableEq, Repr

/-- Who a norm addresses or empowers. Terms defined in Article 1 come first. `instrument` is
    the provision speaking for itself (a definition, a period that simply runs). -/
inductive Actor where
  | head                -- الرئيس: the competent minister, or the head of the government body
  | committee           -- اللجنة: the tenders and auctions committee (Law Art. 9)
  | committeeChair      -- رئيس اللجنة
  | committeeSecretary  -- أمين سر اللجنة
  | minister            -- الوزير: the Minister of Finance
  | ministry            -- الوزارة: the Ministry of Finance
  | department          -- الإدارة: the Ministry's government procurement department
  | govBody             -- الجهة الحكومية
  | competentDept       -- الإدارة المختصة: the body's tenders unit
  | requestingDept      -- الإدارة الطالبة
  | councilOfMinisters  -- مجلس الوزراء
  | primeMinister       -- رئيس مجلس الوزراء
  | bidder              -- المناقص، مقدم العطاء، صاحب العطاء
  | contractor          -- المتعاقد
  | instrument          -- the provision itself
  | other (who : String)
  deriving DecidableEq, Repr

inductive StepKind where
  | proposal        -- اقتراح
  | request         -- طلب
  | recommendation  -- توصية
  | coordination    -- بالتنسيق مع
  | consultation    -- بعد أخذ رأي
  | approval        -- موافقة، اعتماد: an authority approves
  | decision        -- بقرار من: an authority decides
  | consent         -- موافقة: a contracting party agrees
  | notification    -- إخطار
  deriving DecidableEq, Repr

/-- Words `start … start + len - 1` of provision `prov`, counted in its word ids from 0. -/
structure Span where
  prov : Provision
  start : Nat
  len : Nat
  deriving DecidableEq

/-- A span prints as its provision's position, not its text. -/
instance : Repr Span where
  reprPrec s _ := s!"⟨#{s.prov.ix}, {s.start}, {s.len}⟩"

structure Step where
  kind : StepKind
  by_ : Actor
  reasoned : Bool  -- مسببة: the recommendation or decision must state reasons
  span : Span
  deriving Repr

inductive TimeUnit where
  | workingDays | days | weeks | months | years | hours
  | unstated      -- the text gives no unit («فور الانتهاء»)
  deriving DecidableEq, Repr

inductive Bound where
  | within | atLeast | atMost | exactly | lessThan | moreThan
  | unstated      -- the text gives a time or a sum without a figure; `n` / `value` is then 0
  deriving DecidableEq, Repr

/-- A period. `from_` is empty when the text names no start. -/
structure Period where
  n : Nat
  unit : TimeUnit
  bound : Bound
  from_ : String   -- the event it runs from, in our words
  span : Span
  deriving Repr

inductive AmountUnit where
  | qar | percent | count
  | unstated      -- a sum the text names without a figure or unit («كامل التعويض»)
  deriving DecidableEq, Repr

structure Amount where
  value : Nat
  unit : AmountUnit
  bound : Bound
  of_ : String     -- what it is an amount of, or a percentage of
  span : Span
  deriving Repr

inductive EdgeKind where
  | exception         -- استثناءً من: this norm is an exception to the target
  | subjectTo         -- مع مراعاة: this norm yields to the target
  | withoutPrejudice  -- مع عدم الإخلال: the target stands alongside this norm
  | notwithstanding   -- بالرغم من: this norm overrides the target
  | unless            -- ما لم: the target, where it applies, displaces this norm
  | refers            -- وفقاً لـ، المنصوص عليها في: this norm takes something from the target
  deriving DecidableEq, Repr

/-- What an edge on a norm (`Norm.edges`) points at. An edge to another norm is a `Link`. -/
inductive EdgeTarget where
  | article (pos : Nat)  -- a whole article
  | words                -- named in words but not a provision (a case, a fact, "the context")
  deriving DecidableEq, Repr

structure Edge where
  kind : EdgeKind
  target : EdgeTarget
  span : Span
  deriving Repr

/-- What a vote rule governs: whether a meeting is valid (quorum), or how it decides. -/
inductive VoteWhat where
  | quorum | decision
  deriving DecidableEq, Repr

inductive VoteRule where
  | majority | absoluteMajority | twoThirds | unanimity
  deriving DecidableEq, Repr

/-- Counted over the members present, or over all members. -/
inductive VoteBase where
  | present | members
  deriving DecidableEq, Repr

/-- A quorum or a decision rule, such as «بأغلبية أصوات الأعضاء الحاضرين». `chairCasts` is
    set when the chair's side prevails on a tie. -/
structure Vote where
  what : VoteWhat
  rule : VoteRule
  of_ : VoteBase
  chairCasts : Bool
  span : Span
  deriving Repr

/-- How a norm's conditions combine: every one ("الضوابط التالية") or any one
    ("في الحالات الآتية"). -/
inductive CondLogic where
  | all | any
  deriving DecidableEq, Repr

structure Norm where
  id : String
  ix : Nat                 -- its position in `norms` (checked: `indexFaults`)
  art : Nat
  kind : Kind
  actor : Actor
  statement : String       -- the norm in our words, in English
  span : Span              -- the operative words, modal verb included
  conditions : List Span
  logic : CondLogic
  steps : List Step
  periods : List Period
  amounts : List Amount
  edges : List Edge        -- edges to articles and to words; edges to norms are `Link`s
  votes : List Vote := []
  deriving Repr

/-- An edge from one norm to another, written as its own declaration after both norms. `src`
    is the norm whose words state the edge, and `span` those words (in `src`'s article). -/
structure Link where
  src : Norm
  kind : EdgeKind
  dst : Norm
  span : Span

instance : Repr Link where
  reprPrec l _ := s!"⟨{l.src.id} {repr l.kind} {l.dst.id}⟩"

/-- The spans a norm carries itself (its links' spans are on the links). -/
def Norm.spans (n : Norm) : List Span :=
  n.span :: n.conditions ++ n.steps.map (·.span) ++ n.periods.map (·.span) ++
    n.amounts.map (·.span) ++ n.edges.map (·.span) ++ n.votes.map (·.span)

/-- The links a norm states (it is their source). -/
def Norm.links (n : Norm) (links : List Link) : List Link :=
  links.filter (·.src.ix == n.ix)

/-! ## Checks -/

/-- The span lies inside a provision of article `art`, and is not empty. Its provision is the
    one listed at its `ix` (same article and slot), whose word ids are `words[ix]`. -/
def Span.ok (provs : List Provision) (words : List (List Nat)) (art : Nat) (s : Span) : Bool :=
  match provs[s.prov.ix]?, words[s.prov.ix]? with
  | some p, some w => p.art == art && s.prov.art == art && p.slot == s.prov.slot &&
      decide (0 < s.len) && decide (s.start + s.len ≤ w.length)
  | _, _ => false

def Span.contains (s : Span) (prov pos : Nat) : Bool :=
  s.prov.ix == prov && decide (s.start ≤ pos) && decide (pos < s.start + s.len)

/-- Norms with a span outside their article, or out of range: a span of their own, or the
    span of a link they state. -/
def spanFaults (provs : List Provision) (words : List (List Nat)) (norms : List Norm)
    (links : List Link) : List Nat :=
  ((norms.zip (List.range norms.length)).filter fun (n, _) => !(n.spans.all (Span.ok provs words n.art))).map (·.2) ++
  ((links.filter fun l => !(Span.ok provs words l.src.art l.span)).map (·.src.ix))

/-- Norms whose `ix` is not their position in `norms`. -/
def indexFaults (norms : List Norm) : List Nat :=
  ((norms.zip (List.range norms.length)).filter fun (n, i) => n.ix != i).map (·.2)

def EdgeTarget.ok (arts : List Article) : EdgeTarget → Bool
  | .article p => decide (p < arts.length)
  | .words => true

/-- A link's end is in `norms`: the norm at its `ix` has its id. -/
def Norm.listed (norms : List Norm) (n : Norm) : Bool :=
  (norms[n.ix]?.map (·.id)) == some n.id

/-- Norms with an edge to an article that does not exist, or that state a link whose ends are
    not in `norms`. -/
def edgeFaults (arts : List Article) (norms : List Norm) (links : List Link) : List Nat :=
  ((norms.zip (List.range norms.length)).filter fun (n, _) => !(n.edges.all fun e => e.target.ok arts)).map (·.2) ++
  ((links.filter fun l => !(l.src.listed norms && l.dst.listed norms)).map (·.src.ix))

/-- The articles that carry at least one norm. -/
def encoded (arts : List Article) (norms : List Norm) : List Nat :=
  (List.range arts.length).filter fun i => norms.any (·.art == i)

/-- Provisions of encoded articles that no norm quotes. An empty lead-in (a paragraph that is
    only its list) counts as quoted. -/
def coverageFaults (arts : List Article) (words : List (List Nat))
    (norms : List Norm) (links : List Link) : List Nat :=
  (encoded arts norms).flatMap fun i =>
    match arts[i]? with
    | none => []
    | some a =>
      ((List.range a.count).map (a.first + ·)).filter fun j =>
        decide (0 < (words.getD j []).length) &&
        !(norms.any (fun n => n.art == i && n.spans.any (·.prov.ix == j)) ||
          links.any (fun l => l.src.art == i && l.span.prov.ix == j))

/-! ## Markers: the words that make a provision command something -/

inductive Marker where
  | may | mayNot | must
  | exception | subjectTo | withoutPrejudice | notwithstanding | unless
  deriving DecidableEq, Repr

/-- The word classes, as word-id lists, written by the generator from the vocabulary
    (`Gen/Words.lean` prints the words of each). -/
structure MarkerWords where
  may : List Nat            -- يجوز، جاز and their و/ف forms
  must : List Nat           -- يجب، وجب، يتعين، يلتزم، تلتزم and their forms
  forbid : List Nat         -- يحظر and its forms
  neg : List Nat            -- لا، ولا، فلا
  istithna : List Nat       -- استثناء، واستثناء
  min : List Nat            -- من
  muraat : List Nat         -- مراعاة
  ma3 : List Nat            -- مع، ومع
  ikhlal : List Nat         -- الإخلال
  adam : List Nat           -- عدم
  raghm : List Nat          -- الرغم، بالرغم
  lam : List Nat            -- لم
  ma : List Nat             -- ما، وما
  ala : List Nat            -- ألا: after a "must" word it makes a prohibition (يجب ألا)
  deriving Repr

/-- The marker word `w` makes, given the words around it. -/
def MarkerWords.classify (M : MarkerWords) (prev w next : Nat) : Option Marker :=
  if M.may.contains w then (if M.neg.contains prev then some .mayNot else some .may)
  else if M.must.contains w then
    (if M.neg.contains prev then none else if M.ala.contains next then some .mayNot else some .must)
  else if M.forbid.contains w then some .mayNot
  else if M.istithna.contains w && M.min.contains next then some .exception
  else if M.muraat.contains w && M.ma3.contains prev then some .subjectTo
  else if M.ikhlal.contains w && M.adam.contains prev then some .withoutPrejudice
  else if M.raghm.contains w then some .notwithstanding
  else if M.lam.contains w && M.ma.contains prev then some .unless
  else none

/-- Every marker in a word list, as (position, marker). -/
def MarkerWords.scan (M : MarkerWords) (ws : List Nat) : List (Nat × Marker) :=
  (List.range ws.length).filterMap fun i =>
    let prev := if i == 0 then 0 else ws.getD (i - 1) 0   -- word id 0 is reserved: no word
    (M.classify prev (ws.getD i 0) (ws.getD (i + 1) 0)).map (i, ·)

/-- The norm kinds a modal marker can belong to. -/
def Marker.fitsKind : Marker → Kind → Bool
  | .may, k => [Kind.permission, .power, .exemption, .scope, .gate, .penalty, .definition].contains k
  | .mayNot, k => [Kind.prohibition, .exemption, .gate].contains k
  | .must, k => [Kind.duty, .penalty, .gate, .definition, .liability].contains k
  | _, _ => false

def Marker.edgeKind : Marker → Option EdgeKind
  | .exception => some .exception
  | .subjectTo => some .subjectTo
  | .withoutPrejudice => some .withoutPrejudice
  | .notwithstanding => some .notwithstanding
  | .unless => some .unless
  | _ => none

/-- A marker is accounted for when it falls inside the operative span of a norm of a fitting
    kind, or, for an override phrase, inside an edge of the matching kind. -/
def accounted (norms : List Norm) (links : List Link) (art prov pos : Nat) (m : Marker) : Bool :=
  (norms.any fun n => n.art == art &&
    ((n.span.contains prov pos && m.fitsKind n.kind) ||
     n.edges.any fun e => e.span.contains prov pos && m.edgeKind == some e.kind)) ||
  links.any fun l => l.src.art == art && l.span.contains prov pos && m.edgeKind == some l.kind

/-- Markers in encoded articles that no norm or edge accounts for, as
    (provision, word position, marker). -/
def markerFaults (M : MarkerWords) (arts : List Article) (words : List (List Nat))
    (norms : List Norm) (links : List Link) : List (Nat × Nat × Marker) :=
  (encoded arts norms).flatMap fun i =>
    match arts[i]? with
    | none => []
    | some a =>
      ((List.range a.count).map (a.first + ·)).flatMap fun j =>
        ((M.scan (words.getD j [])).filter fun (pos, m) => !accounted norms links i j pos m).map
          fun (pos, m) => (j, pos, m)

/-- Every marker in a set of articles (to count what remains to encode). -/
def markersIn (M : MarkerWords) (arts : List Article) (words : List (List Nat)) (is : List Nat) : Nat :=
  is.foldl (fun acc i =>
    match arts[i]? with
    | none => acc
    | some a => acc + ((List.range a.count).foldl (fun s j => s + (M.scan (words.getD (a.first + j) [])).length) 0)) 0

/-! ## Precedence between norms -/

/-- One link as precedence, (yielding norm, prevailing norm): an exception prevails over the
    norm it is an exception to, a notwithstanding norm over its target, and a norm yields to
    what it is subject to and to what displaces it ("unless"). Other links carry no precedence. -/
def Link.precedence (l : Link) : Option (Norm × Norm) :=
  match l.kind with
  | .exception | .notwithstanding => some (l.dst, l.src)
  | .subjectTo | .unless => some (l.src, l.dst)
  | _ => none

/-- Norm-to-norm precedence, as (yielding norm, prevailing norm), by position in `norms`. -/
def precedence (links : List Link) : List (Nat × Nat) :=
  links.filterMap fun l => (l.precedence).map fun (lo, hi) => (lo.ix, hi.ix)

/-- The norms that prevail over `d` (an exception to it, or overriding it), in link order. -/
def prevailingOver (links : List Link) (d : Norm) : List Norm :=
  links.filterMap fun l => match l.precedence with
    | some (lo, hi) => if lo.ix == d.ix then some hi else none
    | none => none

/-! ## Duties stated twice

The Law states a duty and the Regulation restates it (the tender bond: Law 13 ¶1 and Reg 18
¶1). An exception written against one statement does not, in the graph, reach the other. -/

/-- For each pair of statements of one duty, the norms that prevail over one statement and not
    over the other, as (the statement they prevail over, the twin they miss, the norm). -/
def twinGaps (links : List Link) (twins : List (Norm × Norm)) : List (String × String × String) :=
  twins.flatMap fun (a, b) =>
    let pa := prevailingOver links a
    let pb := prevailingOver links b
    let miss (x y : Norm) (px py : List Norm) :=
      (px.filter fun e => !(py.any (·.ix == e.ix))).map fun e => (x.id, y.id, e.id)
    miss a b pa pb ++ miss b a pb pa

end QP
