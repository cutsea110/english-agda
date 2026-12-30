{-# OPTIONS --safe #-}
module English.Lexicon where

open import Agda.Builtin.List using (List; []; _∷_)
open import English.Nominal public

-- Lexical classes encode syntactic subcategorization; semantic frames are
-- separate from those classes. Adding a word typically extends a class.
data Unary : Set where
  leaveV arriveV comeV goV sleepV runV fallV liveV learnV favoriteColorV : Unary

-- Purpose adjuncts initially attach to motion verbs. A controller
-- selecting an infinitive has a different lexical frame.
data Motion : Set where
  departure arrival coming going : Motion

motion-verb : Motion → Unary
motion-verb departure = leaveV
motion-verb arrival = arriveV
motion-verb coming = comeV
motion-verb going = goV

motions : List Motion
motions = departure ∷ arrival ∷ coming ∷ going ∷ []

data ClauseAdjective : Set where
  funA importantA easyClause difficultClause hardClause : ClauseAdjective

clause-adjectives : List ClauseAdjective
clause-adjectives = funA ∷ importantA ∷ easyClause ∷ difficultClause ∷ hardClause ∷ []

-- Both classes license a theme and a to-phrase. Only the alternating
-- class also licenses two NPs in recipient–theme order.
data DativeFrame : Set where
  alternating to-only : DativeFrame

data Transfer : DativeFrame → Set where
  showV giveV : Transfer alternating
  explainV : Transfer to-only

data Binary : Set where
  mentionV readV examineV fixV writeV breakV thankV eatV seeV persuadeNPV : Binary
  transfer : ∀ {f} → Transfer f → Binary

-- The -en form in "a fallen tree" is intransitive. It does not
-- introduce the implicit agent of a passive such as "a broken chair".
data ParticipleSource : Set where
  active-ing result-en : Unary → ParticipleSource
  passive-en : Binary → ParticipleSource

pre-source : PreParticiple → ParticipleSource
pre-source sleepingP = active-ing sleepV
pre-source runningP = active-ing runV
pre-source brokenP = passive-en breakV
pre-source writtenP = passive-en writeV
pre-source fallenP = result-en fallV

pre-participles : List PreParticiple
pre-participles = sleepingP ∷ runningP ∷ brokenP ∷ writtenP ∷ fallenP ∷ []

-- The result complement is selected by the verb, independently of the
-- case and semantic role of the preceding object.
data ComplementCategory : Set where
  adjective-C noun-C infinitive-C : ComplementCategory

data ObjectPredicator : ComplementCategory → Set where
  makeV : ∀ {c} → ObjectPredicator c
  keepV : ObjectPredicator adjective-C
  callV : ObjectPredicator noun-C

data Adverb : Set where
  carefullyAdv quicklyAdv slowlyAdv : Adverb

data Comparison : Set where
  greater equal-degree : Comparison

data Coordinator : Set where
  andC orC butC : Coordinator

data Subordinator : Set where
  becauseC whenC ifC : Subordinator

data Connector : Set where
  coordinate : Coordinator → Connector
  subordinate : Subordinator → Connector

-- Finite inventories for generation and parsing.
atomic-nominals : ∀ {R I M P} → List (NounPhrase R I M P referential)
atomic-nominals =
  pro iP ∷ pro youSgP ∷ pro heP ∷ pro sheP ∷ pro itP ∷ pro weP ∷ pro youPlP ∷ pro theyP ∷
  pro thisP ∷ pro thatP ∷ pro theseP ∷ pro thoseP ∷
  fixed johnName ∷ fixed maryName ∷ fixed benName ∷ fixed patName ∷ fixed colorRed ∷ []

nouns : (c : Countability) → List (Noun c)
nouns count = bookN ∷ problemN ∷ appleN ∷ computerN ∷ chairN ∷ hospitalN ∷ dentistN ∷
              personN ∷ riverN ∷ deerN ∷ throneN ∷ castleN ∷ manN ∷ telescopeN ∷
              boyN ∷ treeN ∷ studentN ∷ teacherN ∷ penN ∷ goalN ∷ thingN ∷ []
nouns mass = waterN ∷ []

relativizers : (h : HeadClass) → List (Relativizer h)
relativizers personal = thatR ∷ whoR ∷ []
relativizers nonpersonal = thatR ∷ whichR ∷ []

adjectives : List Adjective
adjectives = redA ∷ oldA ∷ carefulA ∷ happyA ∷ []

adverbs : List Adverb
adverbs = carefullyAdv ∷ quicklyAdv ∷ slowlyAdv ∷ []

comparisons : List Comparison
comparisons = greater ∷ equal-degree ∷ []

coordinators : List Coordinator
coordinators = andC ∷ orC ∷ butC ∷ []

subordinators : List Subordinator
subordinators = becauseC ∷ whenC ∷ ifC ∷ []

intransitives fixed-complements : List Unary
intransitives = leaveV ∷ arriveV ∷ comeV ∷ goV ∷ sleepV ∷ runV ∷ fallV ∷ liveV ∷ learnV ∷ []
fixed-complements = favoriteColorV ∷ []

binary-lexicon : List Binary
binary-lexicon = mentionV ∷ readV ∷ examineV ∷ fixV ∷ writeV ∷ breakV ∷ thankV ∷ eatV ∷ seeV ∷ persuadeNPV ∷ []

transfers : (f : DativeFrame) → List (Transfer f)
transfers alternating = showV ∷ giveV ∷ []
transfers to-only = explainV ∷ []

object-predicators : (c : ComplementCategory) → List (ObjectPredicator c)
object-predicators adjective-C = makeV ∷ keepV ∷ []
object-predicators noun-C = makeV ∷ callV ∷ []
object-predicators infinitive-C = []

data PrepVerb : Set where
  talkToV sitOnV swimInV : PrepVerb

data SubjectRaiser : Set where
  seemV likelyA : SubjectRaiser

-- A verb can have several frames with the same inflection.
data ComplementForm : Set where
  finite-that finite-question to-infinitive gerund : ComplementForm

data ComplementPredicate : ComplementForm → Set where
  thinkV sayV know-thatV : ComplementPredicate finite-that
  wonderV knowV : ComplementPredicate finite-question
  tryV wantV eagerA readyA : ComplementPredicate to-infinitive
  enjoyV try-ingV : ComplementPredicate gerund

SubjectController : Set
SubjectController = ComplementPredicate to-infinitive

data ObjectRaiser : Set where
  expectV believeV : ObjectRaiser

data ObjectController : Set where
  persuadeV tellV : ObjectController

data ToughAdjective : Set where
  difficultA easyA hardA dangerousA : ToughAdjective

data Gradable : Set where
  difficultG tiredG valuableG : Gradable

prep-verbs : List PrepVerb
prep-verbs = talkToV ∷ sitOnV ∷ swimInV ∷ []

that-verbs : List (ComplementPredicate finite-that)
that-verbs = thinkV ∷ sayV ∷ know-thatV ∷ []

question-verbs : List (ComplementPredicate finite-question)
question-verbs = wonderV ∷ knowV ∷ []

gerund-verbs : List (ComplementPredicate gerund)
gerund-verbs = enjoyV ∷ try-ingV ∷ []

raising-verbs raising-adjectives : List SubjectRaiser
raising-verbs = seemV ∷ []
raising-adjectives = likelyA ∷ []

control-verbs control-adjectives : List SubjectController
control-verbs = tryV ∷ wantV ∷ []
control-adjectives = eagerA ∷ readyA ∷ []

object-raisers : List ObjectRaiser
object-raisers = expectV ∷ believeV ∷ []

object-controllers : List ObjectController
object-controllers = persuadeV ∷ tellV ∷ []

tough-adjectives : List ToughAdjective
tough-adjectives = difficultA ∷ easyA ∷ hardA ∷ dangerousA ∷ []

gradables : List Gradable
gradables = difficultG ∷ tiredG ∷ valuableG ∷ []

unaryFrame : Unary → Argument
unaryFrame leaveV = arg agent physical
unaryFrame arriveV = arg theme physical
unaryFrame comeV = arg theme physical
unaryFrame goV = arg agent physical
unaryFrame liveV = arg experiencer animate
unaryFrame learnV = arg experiencer sentient
unaryFrame runV = arg agent animate
unaryFrame fallV = arg theme physical
unaryFrame sleepV = arg experiencer animate
unaryFrame favoriteColorV = arg theme any

adjectiveFrame : Adjective → Argument
adjectiveFrame redA = arg theme physical
adjectiveFrame oldA = arg theme any
adjectiveFrame carefulA = arg experiencer sentient
adjectiveFrame happyA = arg experiencer sentient

-- Coarse restrictions on the bearer of a predicative noun. These
-- check compatibility, not whether a person really is a teacher.
nounFrame : ∀ {c} → Noun c → Argument
nounFrame personN = arg theme human
nounFrame boyN = arg theme human
nounFrame manN = arg theme human
nounFrame studentN = arg theme human
nounFrame teacherN = arg theme human
nounFrame dentistN = arg theme human
nounFrame deerN = arg theme animate
nounFrame thingN = arg theme any
nounFrame problemN = arg theme any
nounFrame _ = arg theme inanimate

binaryFrame : Binary → Argument × Argument
binaryFrame mentionV = arg agent sentient , arg theme any
binaryFrame readV = arg agent sentient , arg theme physical
binaryFrame examineV = arg agent sentient , arg patient any
binaryFrame writeV = arg agent sentient , arg theme physical
binaryFrame breakV = arg agent physical , arg patient physical
binaryFrame fixV = arg agent sentient , arg patient physical
binaryFrame thankV = arg experiencer human , arg recipient animate
binaryFrame eatV = arg agent animate , arg theme edible
binaryFrame seeV = arg experiencer sentient , arg stimulus physical
binaryFrame persuadeNPV = arg agent sentient , arg patient sentient
binaryFrame (transfer showV) = arg agent sentient , arg theme any
binaryFrame (transfer giveV) = arg agent sentient , arg theme any
binaryFrame (transfer explainV) = arg agent sentient , arg content any

recipientFrame : ∀ {f} → Transfer f → Argument
recipientFrame _ = arg recipient sentient

objectPredicateFrame : ∀ {c} → ObjectPredicator c → Argument × Argument
objectPredicateFrame makeV = arg stimulus any , arg patient any
objectPredicateFrame keepV = arg agent sentient , arg patient any
objectPredicateFrame callV = arg agent sentient , arg theme any

prepFrame : PrepVerb → Argument × Argument
prepFrame talkToV = arg agent sentient , arg recipient animate
prepFrame sitOnV = arg agent animate , arg location physical
prepFrame swimInV = arg agent animate , arg location physical

-- The two readings of adjunct "with" have different semantic arguments.
instrumentFrame : Argument
instrumentFrame = arg tool physical

possessionFrame : Argument × Argument
possessionFrame = arg possessor animate , arg theme physical

complementFrame : ∀ {f} → ComplementPredicate f → Argument
complementFrame thinkV = arg experiencer sentient
complementFrame sayV = arg agent sentient
complementFrame know-thatV = arg experiencer sentient
complementFrame knowV = arg experiencer sentient
complementFrame wonderV = arg experiencer sentient
complementFrame tryV = arg agent sentient
complementFrame wantV = arg experiencer sentient
complementFrame eagerA = arg experiencer sentient
complementFrame readyA = arg experiencer any
complementFrame enjoyV = arg experiencer sentient
complementFrame try-ingV = arg agent sentient

subjectControlFrame : SubjectController → Argument
subjectControlFrame = complementFrame

objectControlFrame : ObjectController → Argument × Argument
objectControlFrame persuadeV = binaryFrame persuadeNPV
objectControlFrame tellV = arg agent sentient , arg recipient animate

objectRaisingFrame : ObjectRaiser → Argument
objectRaisingFrame expectV = arg experiencer sentient
objectRaisingFrame believeV = arg experiencer sentient

-- No argument frame for the subject of a subject raiser, nor for the
-- raised object of an object raiser: those are not their semantic arguments.
