{-# OPTIONS --safe #-}
module English.Lexicon where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)
open import English.Inventory using (enumerate)
open import English.Nominal public
open import English.Verbs public

-- Lexical classes encode syntactic subcategorization; semantic frames are
-- separate from those classes. Adding a word typically extends a class.
data Unary : Set where
  passV walkV winV happenV stayV giveUpV : Unary
  sleepV runV fallV liveV learnV permitV understandV singV favoriteColorV : Unary
  lexical-sv : VerbUse subject-only → Unary

-- Preserve the short names used in trees and meaning equations.
pattern phoneV = lexical-sv (licensed-use callL refl)
pattern leaveV = lexical-sv (licensed-use leaveL refl)
pattern readActivityV = lexical-sv (licensed-use readL refl)
pattern drinkActivityV = lexical-sv (licensed-use drinkL refl)
pattern arriveV = lexical-sv (licensed-use arriveL refl)
pattern comeV = lexical-sv (licensed-use comeL refl)
pattern goV = lexical-sv (licensed-use goL refl)

pattern departure = for-purpose (licensed-use leaveL refl) refl
pattern arrival = for-purpose (licensed-use arriveL refl) refl
pattern coming = for-purpose (licensed-use comeL refl) refl
pattern going = for-purpose (licensed-use goL refl) refl

purpose-unary : PurposeVerb subject-only → Unary
purpose-unary m = lexical-sv (host-use m)

-- Directional home needs no preposition and is not a direct object.
data HomeMotion : Set where
  comeHome goHome runHome : HomeMotion

home-verb : HomeMotion → Unary
home-verb comeHome = comeV
home-verb goHome = goV
home-verb runHome = runV

home-motions : List HomeMotion
home-motions = comeHome ∷ goHome ∷ runHome ∷ []

data ToughAdjective : Set where
  difficultA easyA hardA dangerousA : ToughAdjective

-- A Tough predicate and its extraposed paraphrase evaluate the same
-- event. A finite complement requires a separate lexical frame.
data ClauseAdjective : Set where
  funA importantA possibleA : ClauseAdjective
  toughClause : ToughAdjective → ClauseAdjective

pattern easyClause = toughClause easyA
pattern difficultClause = toughClause difficultA
pattern hardClause = toughClause hardA

data FiniteAdjective : Set where
  clearThat obviousThat importantThat possibleThat likelyThat : FiniteAdjective

finite-adjectives : List FiniteAdjective
finite-adjectives = clearThat ∷ obviousThat ∷ importantThat ∷ possibleThat ∷ likelyThat ∷ []

-- Both classes license a theme and a to-phrase. Only the alternating
-- class also licenses two NPs in recipient–theme order.
data DativeFrame : Set where
  alternating to-only : DativeFrame

data Transfer : DativeFrame → Set where
  showV giveV : Transfer alternating
  explainV : Transfer to-only

data Binary : Set where
  recommendV chooseV faceV : Binary
  knowObjectV surpriseV mentionV examineV fixV writeV breakV thankV eatV seeV hearV crossV persuadeNPV : Binary
  transfer : ∀ {f} → Transfer f → Binary
  lexical-svo : VerbUse direct-np → Binary
  phrasal : ParticleVerb → Binary

pattern phoneObjectV = lexical-svo (licensed-use callL refl)
pattern leavePlaceV = lexical-svo (licensed-use leaveL refl)
pattern readV = lexical-svo (licensed-use readL refl)
pattern drinkV = lexical-svo (licensed-use drinkL refl)

purpose-binary : PurposeVerb direct-np → Binary
purpose-binary m = lexical-svo (host-use m)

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
  adjective-C noun-C infinitive-C gerund-C bare-C participle-C : ComplementCategory

data ObjectPredicator : ComplementCategory → Set where
  makeV : ∀ {c} → ObjectPredicator c
  keepV findV seeAsV : ObjectPredicator adjective-C
  lexical-svoc : VerbUse object-and-nominal → ObjectPredicator noun-C

pattern callV = lexical-svoc (licensed-use callL refl)

-- Only selected predicators admit an anticipatory object.
data ObjectExtraposer : Set where
  findIt makeIt : ObjectExtraposer

object-extraposers : List ObjectExtraposer
object-extraposers = findIt ∷ makeIt ∷ []

extraposer-verb : ObjectExtraposer → ObjectPredicator adjective-C
extraposer-verb findIt = findV
extraposer-verb makeIt = makeV

-- In the default reading of find, the evaluator is the implicit
-- infinitival subject. An overt for-phrase overrides this choice.
implicit-actor : ∀ {A : Set} → ObjectPredicator adjective-C → A → A → A
implicit-actor findV matrix fallback = matrix
implicit-actor _ matrix fallback = fallback

-- The bare infinitive describes the whole event. The lexical entry
-- also determines whether participles and a matrix passive are available.
data EventVerb : Set where
  seeEvent hearEvent makeEvent letEvent haveEvent : EventVerb

record EventFrame : Set where
  constructor event-frame
  field
    initiator : Argument
    takes-parts passivizes : Bool
open EventFrame public

eventFrame : EventVerb → EventFrame
eventFrame seeEvent  = event-frame (arg experiencer sentient) true true
eventFrame hearEvent = event-frame (arg experiencer sentient) true true
eventFrame makeEvent = event-frame (arg stimulus any) false true
eventFrame letEvent  = event-frame (arg agent sentient) false false
eventFrame haveEvent = event-frame (arg agent sentient) true false

event-verbs : List EventVerb
event-verbs = seeEvent ∷ hearEvent ∷ makeEvent ∷ letEvent ∷ haveEvent ∷ []

data EventForm (r : EventVerb) : Set where
  whole : EventForm r
  ongoing : takes-parts (eventFrame r) ≡ true → EventForm r

-- Secondary predicates have no overt subject of their own.
data AsState (a : Adjective) : Set where
  temporary : state-use a ≡ permitted → AsState a

data Secondary : Set where
  secondary-adj : (a : Adjective) → AsState a → Secondary
  secondary-noun : Number → Modifier → Noun count → Secondary

-- Names retained for older trees. The index below does not use them.
tired-state : AsState tiredA
tired-state = temporary refl

happy-state : AsState happyA
happy-state = temporary refl

-- The unit and availability of an absolute measure are determined by
-- the same row. For example younger allows a difference in years only.
data Age : Set where
  age-adj : (a : Adjective) (u : ExtentUse) → measurement a ≡ age-units u → Age

data Scale : Dimension → Set where
  age-scale : Age → Scale temporal
  length-scale : (a : Adjective) (u : ExtentUse) → measurement a ≡ length-units u → Scale spatial

age-adjective : Age → Adjective
age-adjective (age-adj a _ _) = a

scale-adjective : ∀ {d} → Scale d → Adjective
scale-adjective (age-scale a) = age-adjective a
scale-adjective (length-scale a _ _) = a

absolute-scale : ∀ {d} → Scale d → Bool
absolute-scale (age-scale (age-adj _ absolute-and-difference _)) = true
absolute-scale (age-scale (age-adj _ difference-only _)) = false
absolute-scale (length-scale _ absolute-and-difference _) = true
absolute-scale (length-scale _ difference-only _) = false

pattern older-age = age-adj oldA absolute-and-difference refl
pattern younger-age = age-adj youngA difference-only refl
pattern width-scale = length-scale wideA absolute-and-difference refl
pattern height-scale = length-scale tallA absolute-and-difference refl

-- Each row can contribute to several indexes. Proofs for constructing
-- a tree are obtained while inspecting the row, never supplied by a
-- separate list of eligible words.
private
  record Index : Set where
    constructor index
    field
      states : List Secondary
      ages : List (Scale temporal)
      lengths : List (Scale spatial)

  add-state : Adjective → Index → Index
  add-state a i@(index ss ts ls) with state-use a in ok
  ... | permitted = index (secondary-adj a (temporary ok) ∷ ss) ts ls
  ... | excluded = i
  ... | undecided = i

  add-scale : Adjective → Index → Index
  add-scale a i@(index ss ts ls) with measurement a in ok
  ... | age-units u = index ss (age-scale (age-adj a u ok) ∷ ts) ls
  ... | length-units u = index ss ts (length-scale a u ok ∷ ls)
  ... | no-units = i
  ... | units-undecided = i

  collect : List Adjective → Index
  collect [] = index [] [] []
  collect (a ∷ as) = add-state a (add-scale a (collect as))

  inventory : Index
  inventory = collect adjectives

state-predicates : List Secondary
state-predicates = Index.states inventory

scales : (d : Dimension) → List (Scale d)
scales temporal = Index.ages inventory
scales spatial = Index.lengths inventory
scales monetary = []

-- The first nominal reading is distributive, one role per subject.
indefinite : (n : Number) → Determiner count n
indefinite singular = aD
indefinite plural = barePlural

data PlaceWord : Set where
  hereAdv thereAdv : PlaceWord

place-words : List PlaceWord
place-words = hereAdv ∷ thereAdv ∷ []

data TimeWord : Set where
  nowAdv thenAdv : TimeWord

time-words : List TimeWord
time-words = nowAdv ∷ thenAdv ∷ []

-- Frequency modifiers with negative force can trigger subject–auxiliary
-- inversion when preposed. Ordinary manner adverbs do not license it.
data Frequency : Set where
  neverAdv rarelyAdv seldomAdv hardlyEverAdv : Frequency

frequencies : List Frequency
frequencies = neverAdv ∷ rarelyAdv ∷ seldomAdv ∷ hardlyEverAdv ∷ []

data Comparison : Set where
  greater equal-degree no-greater lesser much-greater twice-equal : Comparison

data Grade : Set where
  higher increasing intensified reduced-degree doubled : Grade
  highest : Domain → Grade

numerals : List Numeral
numerals = oneNum ∷ twoNum ∷ threeNum ∷ fourNum ∷ fiveNum ∷ sixNum ∷ sevenNum ∷ eightNum ∷ nineNum ∷ tenNum ∷ []

units : (d : Dimension) → List (MeasureUnit d)
units temporal = hourU ∷ dayU ∷ yearU ∷ []
units spatial = mileU ∷ meterU ∷ []
units monetary = dollarU ∷ []

-- A bare quantity and a for-phrase have different forms but can
-- measure the same interval. Distance requires a path of motion.
data SpanForm : Set where
  bare-span for-span : SpanForm

covers-distance : Unary → Bool
covers-distance walkV = true
covers-distance runV = true
covers-distance comeV = true
covers-distance goV = true
covers-distance _ = false

-- The price sense of cost selects a monetary complement. It is
-- not licensed as a plain unary verb or a passivizable binary.
data MeasureVerb : Dimension → Set where
  costV : MeasureVerb monetary

measureFrame : ∀ {d} → MeasureVerb d → Argument
measureFrame costV = arg theme any

data Standard (A : Set) : Set where
  nominal-standard : A → Standard A
  clause-standard : A → Tense → Standard A

data AdverbDegree (A : Set) : Set where
  adverb-comparative adverb-superlative : AdverbDegree A
  adverb-standard : Comparison → Standard A → AdverbDegree A

data AmountHead : Set where
  possessed-amount : AmountHead
  object-amount : Binary → AmountHead

data Trend : Set where
  moreT lessT : Trend

data Coordinator : Set where
  andC orC butC : Coordinator

data PurposeIntro : Set where
  inOrder soAs : PurposeIntro

purpose-intros : List PurposeIntro
purpose-intros = inOrder ∷ soAs ∷ []

data Subordinator : Set where
  becauseC whenC ifC soThatC inOrderThatC : Subordinator

data Connector : Set where
  coordinate : Coordinator → Connector
  subordinate : Subordinator → Connector

-- We model the purpose reading of so that here. A result reading
-- would need a separate interpretation even with the same spelling.
purpose-connector : Connector → Bool
purpose-connector (subordinate soThatC) = true
purpose-connector (subordinate inOrderThatC) = true
purpose-connector _ = false

-- A noun may select a complete clause. In this written fragment
-- only fact also licenses the unmarked content clause.
data DeclarativeMarker : Set where
  thatC zeroC : DeclarativeMarker

licenses-content : ∀ {c} → Noun c → DeclarativeMarker → Bool
licenses-content newsN thatC = true
licenses-content ideaN thatC = true
licenses-content factN _ = true
licenses-content _ _ = false

-- Finite inventories for generation and parsing.
atomic-nominals : ∀ {R I M P G D} {C : ∀ {c} → Noun c → Set} → List (NounPhrase R I M P G D C referential)
atomic-nominals =
  pro iP ∷ pro youSgP ∷ pro heP ∷ pro sheP ∷ pro itP ∷ pro weP ∷ pro youPlP ∷ pro theyP ∷
  pro thisP ∷ pro thatP ∷ pro theseP ∷ pro thoseP ∷
  fixed johnName ∷ fixed maryName ∷ fixed benName ∷ fixed patName ∷ fixed tomName ∷ fixed colorRed ∷ this-one ∷ that-one ∷ []

personal-refs : List PersonalRef
personal-refs = iRef ∷ youSgRef ∷ youPlRef ∷ heRef ∷ sheRef ∷ itRef ∷ weRef ∷ theyRef ∷
             name-ref johnName ∷ name-ref maryName ∷ name-ref benName ∷ name-ref patName ∷ name-ref tomName ∷ []

activity-nouns : List ActivityNoun
activity-nouns = hobbyN ∷ jobN ∷ []

private
  with-units : ∀ {d} → List (MeasureUnit d) → List (Noun count) → List (Noun count)
  with-units [] ns = ns
  with-units (u ∷ us) ns = unitN u ∷ with-units us ns

nouns : (c : Countability) → List (Noun c)
nouns count = partyN ∷ bookN ∷ problemN ∷ appleN ∷ computerN ∷ chairN ∷ hospitalN ∷ dentistN ∷
              personN ∷ riverN ∷ deerN ∷ throneN ∷ castleN ∷ manN ∷ telescopeN ∷
              boyN ∷ treeN ∷ studentN ∷ teacherN ∷ penN ∷ goalN ∷ thingN ∷ officeN ∷ singerN ∷ streetN ∷ scientistN ∷ flowerN ∷
              houseN ∷ roofN ∷ eventN ∷ friendN ∷ brotherN ∷ sisterN ∷ factN ∷ ideaN ∷
              with-units (units temporal) (with-units (units spatial) (with-units (units monetary) []))
nouns mass = waterN ∷ weatherN ∷ timeN ∷ newsN ∷ []

relativizers : (h : HeadClass) → List (Relativizer h)
relativizers personal = thatR ∷ whoR ∷ []
relativizers nonpersonal = thatR ∷ whichR ∷ []

adverbs : List Adverb
adverbs = carefullyAdv ∷ quicklyAdv ∷ slowlyAdv ∷ fastAdv ∷ wellAdv ∷ []

comparisons : List Comparison
comparisons = greater ∷ equal-degree ∷ no-greater ∷ lesser ∷ much-greater ∷ twice-equal ∷ []

domains : List Domain
domains = contextual ∷ class-set ∷ of-three ∷ []

grades : List Grade
grades = higher ∷ increasing ∷ intensified ∷ reduced-degree ∷ doubled ∷ highest contextual ∷ highest class-set ∷ highest of-three ∷ []

coordinators : List Coordinator
coordinators = andC ∷ orC ∷ butC ∷ []

subordinators : List Subordinator
subordinators = becauseC ∷ whenC ∷ ifC ∷ soThatC ∷ inOrderThatC ∷ []

intransitives fixed-complements : List Unary
intransitives = index-uses subject-only lexical-sv
  (passV ∷ walkV ∷ sleepV ∷ runV ∷ fallV ∷ liveV ∷ learnV ∷ permitV ∷ understandV ∷ singV ∷
   winV ∷ happenV ∷ stayV ∷ giveUpV ∷ [])
fixed-complements = favoriteColorV ∷ []

binary-lexicon : List Binary
binary-lexicon = index-uses direct-np lexical-svo
  (knowObjectV ∷ surpriseV ∷ mentionV ∷ examineV ∷ fixV ∷ writeV ∷ breakV ∷ thankV ∷ eatV ∷
   seeV ∷ hearV ∷ crossV ∷ persuadeNPV ∷ recommendV ∷ chooseV ∷ faceV ∷ [])

transfers : (f : DativeFrame) → List (Transfer f)
transfers alternating = showV ∷ giveV ∷ []
transfers to-only = explainV ∷ []

object-predicators : (c : ComplementCategory) → List (ObjectPredicator c)
object-predicators adjective-C = makeV ∷ keepV ∷ findV ∷ seeAsV ∷ []
object-predicators noun-C = makeV ∷ index-uses object-and-nominal lexical-svoc []
object-predicators infinitive-C = []
object-predicators gerund-C = []
object-predicators bare-C = []
object-predicators participle-C = []

-- Subject complements with a lexical verb. Keep the inflection shared
-- with other frames (look at), but license each complement separately.
data LinkVerb : Set where
  becomeV lookV : LinkVerb

data LinkSense : Set where
  change-of-state appearance : LinkSense

record LinkEntry : Set where
  constructor link-entry
  field
    base-spelling singular-spelling past-spelling ing-spelling participle-spelling : String
    sense : LinkSense
    adjective-use nominal-use : Usage

linkFrame : LinkVerb → LinkEntry
linkFrame becomeV = link-entry "become" "becomes" "became" "becoming" "become" change-of-state permitted permitted
linkFrame lookV = link-entry "look" "looks" "looked" "looking" "looked" appearance permitted excluded

link-verbs : List LinkVerb
link-verbs = enumerate LinkVerb

data PrepVerb : Set where
  goToV talkToV sitOnV swimInV liveInV standOnV lookAtV : PrepVerb

-- Selection of a PP alone does not license promotion of its object.
prep-passive-use : PrepVerb → Usage
prep-passive-use lookAtV = permitted
prep-passive-use talkToV = permitted
prep-passive-use _ = undecided

-- The preposition is selected by the verb. Its object can itself
-- contain an of phrase, as in on [the roof of which].
data PrepPath : Set where
  simple-path : PrepPath
  via-noun : Noun count → PrepPath

-- Interrogative adjuncts are distinct from the relative markers below.
data QuestionAdverb : Set where
  whereQ whenQ whyQ howQ howLongQ howFarQ : QuestionAdverb

question-adverbs : List QuestionAdverb
question-adverbs = enumerate QuestionAdverb

-- The complement of be can ask for a location, time or condition.
predicative-adverb : QuestionAdverb → Bool
predicative-adverb whereQ = true
predicative-adverb whenQ = true
predicative-adverb howQ = true
predicative-adverb _ = false

data RelativeAdverb : Set where
  whereR whenR : RelativeAdverb

data SubjectRaiser : Set where
  seemV likelyA haveToV needToV : SubjectRaiser

-- A verb can have several frames with the same inflection.
data ComplementForm : Set where
  finite-that finite-question to-infinitive gerund : ComplementForm

data ComplementPredicate : ComplementForm → Set where
  thinkV sayV know-thatV believe-thatV : ComplementPredicate finite-that
  askV wonderV knowV : ComplementPredicate finite-question
  tryV wantV dareV eagerA readyA ableA : ComplementPredicate to-infinitive
  enjoyV mindV try-ingV : ComplementPredicate gerund

-- The experimental sense of try controls its complement's subject.
data AllowsOvert : ComplementPredicate gerund → Set where
  enjoy-overt : AllowsOvert enjoyV
  mind-overt : AllowsOvert mindV

SubjectController : Set
SubjectController = ComplementPredicate to-infinitive

data ObjectRaiser : Set where
  expectV believeV : ObjectRaiser

data ObjectController : Set where
  requestV persuadeV tellV : ObjectController

data Degree : Set where
  tooDeg enoughDeg : Degree

-- The adjectives in this fragment are gradable. Retain the original
-- notation for the three examples that predate the adjective inventory.
Gradable : Set
Gradable = Adjective

pattern difficultG = difficultAdj
pattern tiredG = tiredA
pattern valuableG = valuableA

prep-verbs : List PrepVerb
prep-verbs = enumerate PrepVerb

that-verbs : List (ComplementPredicate finite-that)
that-verbs = thinkV ∷ sayV ∷ know-thatV ∷ believe-thatV ∷ []

question-verbs : List (ComplementPredicate finite-question)
question-verbs = askV ∷ wonderV ∷ knowV ∷ []

gerund-verbs : List (ComplementPredicate gerund)
gerund-verbs = enjoyV ∷ mindV ∷ try-ingV ∷ []

raising-verbs raising-adjectives : List SubjectRaiser
raising-verbs = seemV ∷ haveToV ∷ needToV ∷ []
raising-adjectives = likelyA ∷ []

control-verbs control-adjectives : List SubjectController
control-verbs = tryV ∷ wantV ∷ dareV ∷ []
control-adjectives = eagerA ∷ readyA ∷ ableA ∷ []

object-raisers : List ObjectRaiser
object-raisers = expectV ∷ believeV ∷ []

object-controllers : List ObjectController
object-controllers = requestV ∷ persuadeV ∷ tellV ∷ []

tough-adjectives : List ToughAdjective
tough-adjectives = difficultA ∷ easyA ∷ hardA ∷ dangerousA ∷ []

clause-adjectives : List ClauseAdjective
clause-adjectives = funA ∷ importantA ∷ possibleA ∷ lift-tough tough-adjectives
  where
  lift-tough : List ToughAdjective → List ClauseAdjective
  lift-tough [] = []
  lift-tough (a ∷ as) = toughClause a ∷ lift-tough as

gradables : List Gradable
gradables = adjectives

unaryFrame : Unary → Argument
unaryFrame winV = arg agent sentient
unaryFrame happenV = arg theme any
unaryFrame stayV = arg theme physical
unaryFrame giveUpV = arg agent sentient
unaryFrame (lexical-sv u) = VerbFrame.roles (use-frame u)
unaryFrame liveV = arg experiencer animate
unaryFrame learnV = arg experiencer sentient
unaryFrame singV = arg agent animate
unaryFrame understandV = arg experiencer sentient
-- Intransitive permit as in "if time permits".
unaryFrame permitV = arg theme any
unaryFrame passV = arg agent sentient
unaryFrame walkV = arg agent animate
unaryFrame runV = arg agent animate
unaryFrame fallV = arg theme physical
unaryFrame sleepV = arg experiencer animate
unaryFrame favoriteColorV = arg theme any

-- Coarse restrictions on the bearer of a predicative noun. These
-- check compatibility, not whether a person really is a teacher.
nounFrame : ∀ {c} → Noun c → Argument
nounFrame friendN = arg theme human
nounFrame sisterN = arg theme human
nounFrame brotherN = arg theme human
nounFrame personN = arg theme human
nounFrame boyN = arg theme human
nounFrame manN = arg theme human
nounFrame studentN = arg theme human
nounFrame teacherN = arg theme human
nounFrame singerN = arg theme human
nounFrame scientistN = arg theme human
nounFrame dentistN = arg theme human
nounFrame deerN = arg theme animate
nounFrame thingN = arg theme any
nounFrame problemN = arg theme any
nounFrame _ = arg theme inanimate

binaryFrame : Binary → Argument × Argument
binaryFrame recommendV = arg agent sentient , arg theme any
binaryFrame chooseV = arg agent sentient , arg theme any
binaryFrame faceV = arg experiencer sentient , arg theme any
binaryFrame (lexical-svo u) = VerbFrame.roles (use-frame u)
binaryFrame (phrasal (paired _ u)) = VerbFrame.roles (use-frame u)
binaryFrame knowObjectV = arg experiencer sentient , arg theme any
binaryFrame surpriseV = arg stimulus any , arg experiencer sentient
binaryFrame mentionV = arg agent sentient , arg theme any
binaryFrame examineV = arg agent sentient , arg patient any
binaryFrame writeV = arg agent sentient , arg theme physical
binaryFrame breakV = arg agent physical , arg patient physical
binaryFrame fixV = arg agent sentient , arg patient physical
binaryFrame thankV = arg experiencer human , arg recipient animate
binaryFrame eatV = arg agent animate , arg theme edible
binaryFrame seeV = arg experiencer sentient , arg stimulus physical
binaryFrame hearV = arg experiencer sentient , arg stimulus physical-or-information
binaryFrame crossV = arg agent physical , arg location physical
binaryFrame persuadeNPV = arg agent sentient , arg patient sentient
binaryFrame (transfer showV) = arg agent sentient , arg theme any
binaryFrame (transfer giveV) = arg agent sentient , arg theme any
binaryFrame (transfer explainV) = arg agent sentient , arg content any

recipientFrame : ∀ {f} → Transfer f → Argument
recipientFrame _ = arg recipient sentient

objectPredicateFrame : ∀ {c} → ObjectPredicator c → Argument × Argument
objectPredicateFrame makeV = arg stimulus any , arg patient any
objectPredicateFrame findV = arg experiencer sentient , arg theme any
objectPredicateFrame seeAsV = objectPredicateFrame findV
objectPredicateFrame keepV = arg agent sentient , arg patient any
objectPredicateFrame (lexical-svoc u) = VerbFrame.roles (use-frame u)

prepFrame : PrepVerb → Argument × Argument
prepFrame lookAtV = arg experiencer sentient , arg stimulus physical
prepFrame goToV = arg agent physical , arg goal any
prepFrame liveInV = arg experiencer animate , arg location physical
prepFrame standOnV = arg agent animate , arg location physical
prepFrame talkToV = arg agent sentient , arg recipient animate
prepFrame sitOnV = arg agent animate , arg location physical
prepFrame swimInV = arg agent animate , arg location physical

-- The two readings of adjunct "with" have different semantic arguments.
instrumentFrame : Argument
instrumentFrame = arg tool physical

possessionFrame : Argument × Argument
possessionFrame = arg possessor animate , arg theme physical

complementFrame : ∀ {f} → ComplementPredicate f → Argument
complementFrame believe-thatV = arg experiencer sentient
complementFrame thinkV = arg experiencer sentient
complementFrame sayV = arg agent sentient
complementFrame know-thatV = arg experiencer sentient
complementFrame knowV = arg experiencer sentient
complementFrame askV = arg agent sentient
complementFrame wonderV = arg experiencer sentient
complementFrame tryV = arg agent sentient
complementFrame wantV = arg experiencer sentient
complementFrame eagerA = arg experiencer sentient
complementFrame readyA = arg experiencer any
complementFrame ableA = arg experiencer any
complementFrame dareV = arg agent sentient
complementFrame mindV = arg experiencer sentient
complementFrame enjoyV = arg experiencer sentient
complementFrame try-ingV = arg agent sentient

subjectControlFrame : SubjectController → Argument
subjectControlFrame = complementFrame

objectControlFrame : ObjectController → Argument × Argument
objectControlFrame persuadeV = binaryFrame persuadeNPV
objectControlFrame requestV = arg agent sentient , arg recipient animate
objectControlFrame tellV = arg agent sentient , arg recipient animate

objectRaisingFrame : ObjectRaiser → Argument
objectRaisingFrame expectV = arg experiencer sentient
objectRaisingFrame believeV = arg experiencer sentient

-- No argument frame for the subject of a subject raiser, nor for the
-- raised object of an object raiser: those are not their semantic arguments.
