{-# OPTIONS --safe #-}
module English.Lexicon where

open import Agda.Builtin.List using (List; []; _∷_)
open import English.Features public

-- Lexical classes encode syntactic subcategorization; semantic frames are
-- separate from those classes. Adding a word typically extends a class.
data Unary : Set where
  leaveV arriveV sleepV carefulV favoriteColorV : Unary

data Binary : Set where
  mentionV readV examineV fixV thankV eatV : Binary

-- Finite inventories for the present declarative fragment.
nominals : List (NP referential)
nominals =
  pro iP ∷ pro youSgP ∷ pro heP ∷ pro sheP ∷ pro itP ∷ pro weP ∷ pro youPlP ∷ pro theyP ∷
  ref johnE ∷ ref maryE ∷ ref benE ∷ ref dentistE ∷ ref patE ∷ ref personE ∷
  ref problemE ∷ ref bookE ∷ ref computerE ∷ ref hospitalE ∷ ref chairE ∷
  ref riverE ∷ ref redE ∷ ref appleE ∷ ref deerE ∷ ref throneE ∷ ref castleE ∷ []

unary-lexicon : List Unary
unary-lexicon = leaveV ∷ arriveV ∷ sleepV ∷ carefulV ∷ favoriteColorV ∷ []

binary-lexicon : List Binary
binary-lexicon = mentionV ∷ readV ∷ examineV ∷ fixV ∷ thankV ∷ eatV ∷ []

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
unaryFrame carefulV = arg experiencer sentient
unaryFrame favoriteColorV = arg theme any

binaryFrame : Binary → Argument × Argument
binaryFrame mentionV = arg agent sentient , arg theme any
binaryFrame readV = arg agent sentient , arg theme physical
binaryFrame examineV = arg agent sentient , arg patient any
binaryFrame fixV = arg agent sentient , arg patient physical
binaryFrame thankV = arg experiencer human , arg recipient animate
binaryFrame eatV = arg agent animate , arg theme edible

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
