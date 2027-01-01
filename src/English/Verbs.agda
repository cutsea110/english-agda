{-# OPTIONS --safe #-}
module English.Verbs where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)
open import English.Features
open import English.Inventory using (enumerate)

-- One paradigm per lemma. The same sense can occur with more than
-- one valency, and two uses of the same lemma can have different senses.
data VerbLemma : Set where
  callL leaveL readL arriveL comeL goL : VerbLemma

data VerbSense : Set where
  phoneSense nameSense leaveSense readSense arriveSense comeSense goSense : VerbSense

record VerbParadigm : Set where
  constructor conjugation
  field
    base third-singular preterite present-participle past-participle : String

data Valency : Set where
  subject-only direct-np object-and-nominal : Valency

-- C predicates something of O and does not introduce a third participant.
Roles : Valency → Set
Roles subject-only = Argument
Roles direct-np = Argument × Argument
Roles object-and-nominal = Argument × Argument

record VerbFrame (v : Valency) : Set where
  constructor frame
  field
    sense : VerbSense
    roles : Roles v
    purpose-use depictive-use : Usage

data Slot (v : Valency) : Set where
  listed : VerbFrame v → Slot v
  ruled-out unassessed : Slot v

record VerbEntry : Set where
  constructor entry
  field
    paradigm : VerbParadigm
    sv : Slot subject-only
    svo : Slot direct-np
    svoc-np : Slot object-and-nominal

-- The last two fields of each frame concern optional adjuncts.
-- Unassessed slots make no negative claim about English.
verb-entry : VerbLemma → VerbEntry
verb-entry callL = entry (conjugation "call" "calls" "called" "calling" "called")
  (listed (frame phoneSense (arg agent sentient) permitted undecided))
  (listed (frame phoneSense (arg agent sentient , arg recipient animate) permitted undecided))
  (listed (frame nameSense (arg agent sentient , arg theme any) undecided undecided))
verb-entry leaveL = entry (conjugation "leave" "leaves" "left" "leaving" "left")
  (listed (frame leaveSense (arg agent physical) permitted permitted))
  (listed (frame leaveSense (arg agent physical , arg location physical) permitted permitted))
  unassessed
verb-entry readL = entry (conjugation "read" "reads" "read" "reading" "read")
  (listed (frame readSense (arg agent sentient) permitted undecided))
  (listed (frame readSense (arg agent sentient , arg theme physical-or-information) permitted undecided))
  unassessed
verb-entry arriveL = entry (conjugation "arrive" "arrives" "arrived" "arriving" "arrived")
  (listed (frame arriveSense (arg theme physical) permitted permitted))
  ruled-out ruled-out
verb-entry comeL = entry (conjugation "come" "comes" "came" "coming" "come")
  (listed (frame comeSense (arg theme physical) permitted permitted))
  ruled-out ruled-out
verb-entry goL = entry (conjugation "go" "goes" "went" "going" "gone")
  (listed (frame goSense (arg agent physical) permitted permitted))
  ruled-out ruled-out

verb-lemmas : List VerbLemma
verb-lemmas = enumerate VerbLemma

slot : (v : Valency) → VerbLemma → Slot v
slot subject-only l = VerbEntry.sv (verb-entry l)
slot direct-np l = VerbEntry.svo (verb-entry l)
slot object-and-nominal l = VerbEntry.svoc-np (verb-entry l)

slot-status : ∀ {v} → Slot v → Usage
slot-status (listed _) = permitted
slot-status ruled-out = excluded
slot-status unassessed = undecided

-- An unlisted use cannot be constructed through the DSL either.
data VerbUse (v : Valency) : Set where
  licensed-use : (l : VerbLemma) → slot-status (slot v l) ≡ permitted → VerbUse v

use-forms : ∀ {v} → VerbUse v → VerbParadigm
use-forms (licensed-use l _) = VerbEntry.paradigm (verb-entry l)

use-frame : ∀ {v} → VerbUse v → VerbFrame v
use-frame {v} (licensed-use l ok) = extract (slot v l) ok
  where
  extract : (s : Slot v) → slot-status s ≡ permitted → VerbFrame v
  extract (listed f) _ = f

-- Collect all the permitted uses in a column, followed by the
-- remaining entries of the legacy class. No per-lemma parser lists.
index-uses : ∀ {A : Set} (v : Valency) → (VerbUse v → A) → List A → List A
index-uses {A} v wrap rest = collect verb-lemmas
  where
  collect : List VerbLemma → List A
  collect [] = rest
  collect (l ∷ ls) with slot-status (slot v l) in ok
  ... | permitted = wrap (licensed-use l ok) ∷ collect ls
  ... | excluded = collect ls
  ... | undecided = collect ls

data PurposeVerb (v : Valency) : Set where
  for-purpose : (u : VerbUse v) → VerbFrame.purpose-use (use-frame u) ≡ permitted → PurposeVerb v

host-use : ∀ {v} → PurposeVerb v → VerbUse v
host-use (for-purpose u _) = u
