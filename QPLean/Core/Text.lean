/-!
# QPLean.Core.Text: the Law and the Regulation as a provision tree

Law No. 24 of 2015 regulating tenders and auctions, and its Executive Regulation (Council of
Ministers Decision No. 16 of 2019), both as amended, written as Lean values.

**The Arabic is the law.** It is the official text, so it decides the structure: an article is
cut into paragraphs (فقرة) and numbered items (بند) where the Arabic typesetting cuts it, and
Article 1 of each instrument into its definitions. The English translation is attached to each
provision when the two texts have the same shape, and to the article as a whole when they do
not (`Article.enAligned`).

A provision is the smallest unit a citation can name: "the first paragraph of this Article",
"item (3) of Article (2)". Every norm and reference in this library points at one. Each
provision is its own declaration, named after its article and slot (`p_reg_81_1` is Reg Art. 81
¶1, `p_reg_81_1_4` its item 4, `p_law_1_1_def3` the third definition of Law Art. 1 ¶1,
`p_lawiss_2_1` ¶1 of the Law's second issuance article), and a norm's spans name the provision
they quote, so a norm depends on exactly the provisions it quotes.

Text is carried twice: verbatim (`Provision.ar`), for people, and as word ids (`Words`), for the
kernel. The Lean kernel cannot afford to decode long Unicode strings, but it compares numbers
fast, so every check that reads the text reads word ids. Word ids are assigned by the generator
after normalising each word (punctuation, tatweel and diacritics removed); the vocabulary is in
`Gen/Words.lean`.
-/

namespace QP

/-! ## Instruments -/

inductive Doc where
  | law  -- Law No. 24 of 2015 regulating tenders and auctions, as amended
  | reg  -- its Executive Regulation, Council of Ministers Decision No. 16 of 2019, as amended
  deriving DecidableEq, Repr

/-- The promulgating instrument's own articles (مواد الإصدار) come before the body. -/
inductive Part where
  | issuance
  | body
  deriving DecidableEq, Repr

inductive InstrKind where
  | law | decreeLaw | comDecision
  deriving DecidableEq, Repr

/-- An amending instrument: Decree-Law No. 18 of 2018, Law No. 17 of 2024, Council of
    Ministers Decision No. 11 of 2022. -/
structure Instrument where
  kind : InstrKind
  num : Nat
  year : Nat
  deriving DecidableEq, Repr

inductive AmendAction where
  | amended | added | repealed
  deriving DecidableEq, Repr

structure Amendment where
  by_ : Instrument
  action : AmendAction
  deriving DecidableEq, Repr

/-! ## Provisions -/

/-- Where a provision sits in its article. Paragraphs are numbered from 1 in the order of the
    Arabic text. An item carries the number printed before it. Definitions are numbered from 1
    within their paragraph. -/
inductive Slot where
  | para (k : Nat)
  | item (k n : Nat)
  | defn (k j : Nat)
  deriving DecidableEq, Repr

def Slot.paraNo : Slot → Nat
  | .para k => k
  | .item k _ => k
  | .defn k _ => k

/-- A provision. `ix` is its position in `provisions` (and in `words`), `art` the position of
    its article in `articles`. `en` is `""` when the English is attached at article level only. -/
structure Provision where
  ix : Nat
  art : Nat
  slot : Slot
  ar : String
  en : String
  deriving DecidableEq, Repr

/-- An article. Its provisions are `provisions[first] … provisions[first + count - 1]`.
    `bis` is 0 for a plain article, 1 for مكرراً, 2 for مكرراً (1), 3 for مكرراً (2). -/
structure Article where
  key : String
  doc : Doc
  part : Part
  num : Nat
  bis : Nat
  chapterAr : String
  captionAr : String
  captionEn : String
  amendments : List Amendment
  first : Nat
  count : Nat
  paras : Nat
  enAligned : Bool
  deriving Repr

def Article.isBody (a : Article) : Bool := a.part == .body

/-! ## Structural checks

Each returns its faults; the generated theorems state the exact list. -/

/-- Articles own consecutive, non-overlapping runs of provisions, in order, covering all of
    them; and each provision names the article that owns it. Faults are article keys. -/
def rangeFaults (arts : List Article) (provs : List Provision) : List Nat :=
  let rec go : List Article → Nat → Nat → List Nat
    | [], i, next => if next == provs.length then [] else [i]
    | a :: rest, i, next =>
        let own := (List.range a.count).all fun j =>
          match provs[a.first + j]? with
          | some p => p.art == i
          | none => false
        (if a.first == next && decide (0 < a.count) && own then [] else [i]) ++
          go rest (i + 1) (a.first + a.count)
  go arts 0 0

/-- Provisions whose `ix` is not their position in `provisions`. -/
def provIndexFaults (provs : List Provision) : List Nat :=
  ((provs.zip (List.range provs.length)).filter fun (p, i) => p.ix != i).map (·.2)

/-- One step of a well-formed article: after `s` may come the next paragraph, the next item of
    the same paragraph, or the next definition of the same paragraph. -/
def Slot.follows (s t : Slot) : Bool :=
  match t with
  | .para k => k == s.paraNo + 1
  | .item k n => k == s.paraNo && (match s with | .item _ m => n == m + 1 | _ => n == 1)
  | .defn k j => k == s.paraNo && (match s with | .defn _ m => j == m + 1 | _ => j == 1)

def slotsOk : List Slot → Bool
  | [] => true
  | [_] => true
  | s :: t :: rest => s.follows t && slotsOk (t :: rest)

/-- Paragraphs are numbered 1, 2, … in order, each item list 1, 2, … and each definition list
    1, 2, …, and the article's paragraph count is right. Faults are article positions. -/
def slotFaults (arts : List Article) (provs : List Provision) : List Nat :=
  ((arts.zip (List.range arts.length)).filter fun (a, _) =>
    let ss := ((List.range a.count).filterMap fun j => provs[a.first + j]?).map (·.slot)
    !(ss.head? == some (.para 1) && slotsOk ss && (ss.getLast?.map Slot.paraNo) == some a.paras)).map
    (·.2)

/-- Article numbering, per instrument and part: 1, then each article is the next *bis* of the
    one before or the next number. A gap here would be an article the ingestion lost. Faults
    are article positions. -/
def numberingFaults (arts : List Article) : List Nat :=
  let ix := arts.zip (List.range arts.length)
  let seq (d : Doc) (p : Part) := ix.filter fun (a, _) => a.doc == d && a.part == p
  let check (xs : List (Article × Nat)) : List Nat :=
    (match xs.head? with
      | some (a, i) => if a.num == 1 && a.bis == 0 then [] else [i]
      | none => []) ++
    (xs.zip (xs.drop 1)).filterMap fun ((a, _), (b, j)) =>
      if (b.num == a.num && b.bis == a.bis + 1) || (b.num == a.num + 1 && b.bis == 0) then none
      else some j
  check (seq .law .issuance) ++ check (seq .law .body) ++ check (seq .reg .issuance) ++ check (seq .reg .body)

/-! ## Definitions (Article 1 of each instrument) -/

/-- A defined term, as word ids. `prov` is the provision holding the definition. -/
structure Defn where
  prov : Nat
  doc : Doc
  term : List Nat
  meaning : List Nat
  deriving Repr

/-- Each definition sits in a definition slot of an Article 1 of its instrument. -/
def Defn.placed (arts : List Article) (provs : List Provision) (d : Defn) : Bool :=
  match provs[d.prov]? with
  | some p => (match p.slot with | .defn _ _ => true | _ => false) &&
      (match arts[p.art]? with | some a => a.doc == d.doc && a.num == 1 && a.isBody | none => false)
  | none => false

def defnPlaceFaults (arts : List Article) (provs : List Provision) (defs : List Defn) : List Nat :=
  (defs.filter fun d => !d.placed arts provs).map (·.prov)

/-- Terms defined twice in the same instrument. -/
def dupTermFaults (defs : List Defn) : List Nat :=
  ((defs.zip (List.range defs.length)).filter fun (d, i) =>
    ((defs.take i).any fun e => e.doc == d.doc && e.term == d.term)).map (·.1.prov)

/-- Terms both instruments define, with their two provisions, split by whether the meanings
    are worded identically. -/
def sharedTerms (defs : List Defn) : List (Nat × Nat × Bool) :=
  (defs.filter (·.doc == .law)).filterMap fun l =>
    (defs.find? fun r => r.doc == .reg && r.term == l.term).map fun r => (l.prov, r.prov, l.meaning == r.meaning)

end QP
