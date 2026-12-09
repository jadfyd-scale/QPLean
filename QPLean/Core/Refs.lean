import QPLean.Core.Text

/-!
# QPLean.Core.Refs: cross-references written in the text

The Law and the Regulation cite each other and themselves in words: "المادة (69) من هذه
اللائحة", "المادة (12) من القانون", "المادة السابقة", "الفقرة الأولى من هذه المادة",
"الفقرتين السابقتين". The generator finds these by pattern in both languages. That step is
code, not proof. Each reference carries its target's claimed position, and the kernel checks
that the target exists: the article, and for a paragraph reference, the paragraph.

Paragraph references can be checked here, and not in a layout-based segmentation, because
paragraphs are the Arabic typesetting's paragraphs (`Core.Text`).
-/

namespace QP

inductive Lang where
  | ar | en
  deriving DecidableEq, Repr

inductive Target where
  /-- An article named by number in an instrument: `pos` is its claimed position. -/
  | art (doc : Doc) (num bis : Nat) (pos : Nat)
  /-- "المادة السابقة" (`back = 1`), "المواد الثلاث السابقة" (one reference per article). -/
  | artBack (back : Nat)
  /-- Paragraph `k` of the article at `pos`: "الفقرة الأولى من هذه المادة",
      "المادة (24 / فقرة ثانية) من القانون". -/
  | para (pos : Nat) (k : Nat)
  /-- "الفقرة السابقة" (`back = 1`), "الفقرتين السابقتين" (`back = 1` and `2`). -/
  | paraBack (back : Nat)
  /-- An instrument outside the two: another law, a decision of the Council of Ministers. Not
      resolvable here; listed. -/
  | external (what : String)
  deriving DecidableEq, Repr

structure TextRef where
  site : Nat    -- the citing provision
  lang : Lang
  words : String
  target : Target
  deriving Repr

def TextRef.resolves (arts : List Article) (provs : List Provision) (r : TextRef) : Bool :=
  match provs[r.site]? with
  | none => false
  | some s =>
    match r.target with
    | .art d n b pos =>
        match arts[pos]? with
        | some a => a.doc == d && a.num == n && a.bis == b && a.isBody
        | none => false
    | .artBack k =>
        match arts[s.art]?, arts[s.art - k]? with
        | some a, some t => decide (0 < k) && decide (k ≤ s.art) && t.doc == a.doc && t.part == a.part
        | _, _ => false
    | .para pos k =>
        match arts[pos]? with
        | some a => decide (1 ≤ k) && decide (k ≤ a.paras)
        | none => false
    | .paraBack k => decide (0 < k) && decide (k < s.slot.paraNo)
    | .external _ => true

def TextRef.isExternal (r : TextRef) : Bool :=
  match r.target with
  | .external _ => true
  | _ => false

/-- References that point nowhere, by position in `refs`. -/
def refFaults (arts : List Article) (provs : List Provision) (refs : List TextRef) : List Nat :=
  ((refs.zip (List.range refs.length)).filter fun (r, _) => !r.resolves arts provs).map (·.2)

/-- References to instruments outside the two, by position in `refs`. -/
def externalRefs (refs : List TextRef) : List Nat :=
  ((refs.zip (List.range refs.length)).filter fun (r, _) => r.isExternal).map (·.2)

/-- The other article a reference names, if it names one: its position. -/
def TextRef.artTarget (provs : List Provision) (r : TextRef) : Option Nat :=
  match provs[r.site]? with
  | none => none
  | some s =>
    match r.target with
    | .art _ _ _ pos => if pos == s.art then none else some pos
    | .artBack k => some (s.art - k)
    | .para pos _ => if pos == s.art then none else some pos
    | _ => none

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertSorted x ys

/-- The articles article `i` cites in language `l`, sorted, without repeats. -/
def citedBy (provs : List Provision) (refs : List TextRef) (l : Lang) (i : Nat) : List Nat :=
  (refs.filter fun r => r.lang == l && (provs[r.site]?.map (·.art)) == some i).foldl
    (fun acc r => match r.artTarget provs with | some t => insertSorted t acc | none => acc) []

/-- Articles whose Arabic and English texts cite different articles:
    (article, Arabic targets, English targets), all as article positions. -/
def refDivergence (arts : List Article) (provs : List Provision) (refs : List TextRef) :
    List (Nat × List Nat × List Nat) :=
  ((List.range arts.length).filterMap fun i =>
    let a := citedBy provs refs .ar i
    let e := citedBy provs refs .en i
    if a == e then none else some (i, a, e))

end QP
