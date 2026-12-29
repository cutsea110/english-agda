{-# OPTIONS --safe #-}
module English.Lexicon where

open import Agda.Builtin.List using (List; []; _∷_)
open import English.Nominal public

-- Lexical classes encode syntactic subcategorization; semantic frames are
-- separate from those classes. Adding a word typically extends a class.
data Unary : Set where
  leaveV arriveV sleepV favoriteColorV : Unary

-- Both classes license a theme and a to-phrase. Only the alternating
-- class also licenses two NPs in recipient–theme order.
data DativeFrame : Set where
  alternating to-only : DativeFrame

data Transfer : DativeFrame → Set where
  showV giveV : Transfer alternating
  explainV : Transfer to-only

data Binary : Set where
  mentionV readV examineV fixV thankV eatV : Binary
  transfer : ∀ {f} → Transfer f → Binary

data ObjectPredicator : Set where
  makeV keepV : ObjectPredicator

-- Finite inventories for the declarative fragment.
atomic-nominals : List (NP referential)
atomic-nominals =
  pro iP ∷ pro youSgP ∷ pro heP ∷ pro sheP ∷ pro itP ∷ pro weP ∷ pro youPlP ∷ pro theyP ∷
  fixed johnName ∷ fixed maryName ∷ fixed benName ∷ fixed patName ∷ fixed colorRed ∷ []

nouns : (c : Countability) → List (Noun c)
nouns count = bookN ∷ problemN ∷ appleN ∷ computerN ∷ chairN ∷ hospitalN ∷ dentistN ∷
              personN ∷ riverN ∷ deerN ∷ throneN ∷ castleN ∷ []
nouns mass = waterN ∷ []

adjectives : List Adjective
adjectives = redA ∷ oldA ∷ carefulA ∷ happyA ∷ []

intransitives fixed-complements : List Unary
intransitives = leaveV ∷ arriveV ∷ sleepV ∷ []
fixed-complements = favoriteColorV ∷ []

binary-lexicon : List Binary
binary-lexicon = mentionV ∷ readV ∷ examineV ∷ fixV ∷ thankV ∷ eatV ∷ []

transfers : (f : DativeFrame) → List (Transfer f)
transfers alternating = showV ∷ giveV ∷ []
transfers to-only = explainV ∷ []

object-predicators : List ObjectPredicator
object-predicators = makeV ∷ keepV ∷ []

data PrepVerb : Set where
  talkToV sitOnV swimInV : PrepVerb

data SubjectRaiser : Set where
  seemV likelyA : SubjectRaiser

data SubjectController : Set where
  tryV eagerA readyA : SubjectController

data ObjectRaiser : Set where
  expectV believeV : ObjectRaiser

data ObjectController : Set where
  persuadeV tellV : ObjectController

data ToughAdjective : Set where
  difficultA easyA hardA dangerousA : ToughAdjective

data Gradable : Set where
  difficultG tiredG valuableG : Gradable

unaryFrame : Unary → Argument
unaryFrame leaveV = arg agent physical
unaryFrame arriveV = arg theme physical
unaryFrame sleepV = arg experiencer animate
unaryFrame favoriteColorV = arg theme any

adjectiveFrame : Adjective → Argument
adjectiveFrame redA = arg theme physical
adjectiveFrame oldA = arg theme any
adjectiveFrame carefulA = arg experiencer sentient
adjectiveFrame happyA = arg experiencer sentient

binaryFrame : Binary → Argument × Argument
binaryFrame mentionV = arg agent sentient , arg theme any
binaryFrame readV = arg agent sentient , arg theme physical
binaryFrame examineV = arg agent sentient , arg patient any
binaryFrame fixV = arg agent sentient , arg patient physical
binaryFrame thankV = arg experiencer human , arg recipient animate
binaryFrame eatV = arg agent animate , arg theme edible
binaryFrame (transfer showV) = arg agent sentient , arg theme any
binaryFrame (transfer giveV) = arg agent sentient , arg theme any
binaryFrame (transfer explainV) = arg agent sentient , arg content any

recipientFrame : ∀ {f} → Transfer f → Argument
recipientFrame _ = arg recipient sentient

objectPredicateFrame : ObjectPredicator → Argument × Argument
objectPredicateFrame makeV = arg stimulus any , arg patient any
objectPredicateFrame keepV = arg agent sentient , arg patient any

prepFrame : PrepVerb → Argument × Argument
prepFrame talkToV = arg agent sentient , arg recipient animate
prepFrame sitOnV = arg agent animate , arg location physical
prepFrame swimInV = arg agent animate , arg location physical

subjectControlFrame : SubjectController → Argument
subjectControlFrame tryV = arg agent sentient
subjectControlFrame eagerA = arg experiencer sentient
subjectControlFrame readyA = arg experiencer any

objectControlFrame : ObjectController → Argument × Argument
objectControlFrame persuadeV = arg agent sentient , arg patient sentient
objectControlFrame tellV = arg agent sentient , arg recipient animate

objectRaisingFrame : ObjectRaiser → Argument
objectRaisingFrame expectV = arg experiencer sentient
objectRaisingFrame believeV = arg experiencer sentient

-- No argument frame for the subject of a subject raiser, nor for the
-- raised object of an object raiser: those are not their semantic arguments.
