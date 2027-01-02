{-# OPTIONS --safe #-}
module English.Syntax where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe public using (Maybe; nothing; just)
open import English.Lexicon public

-- Questions and argument relatives bind exactly one dependency.
-- Subject extraction uses the ordinary subject slot, never a VP gap.
data Dependency : Set
data WhBody : Set
data AdverbBody : Set
data DegreeBody : FrontDegree → Set
data RelativeClause : RelativeUse → HeadClass → Set

Relative : HeadClass → Set
Relative = RelativeClause restrictive
data ContentClause : ∀ {c} → Noun c → Set
data ToClause : Set
data Extraposition : Gap → Set
data Gerund : Set
data ToModifier : Set
data Participle : SubjectKind → Set

-- A noun supplies a referential subject. An absolute construction
-- can instead have an overt expletive ("It raining, ...").
PostParticiple : Set
PostParticiple = Participle referential

NP : SubjectKind → Set
NP = NounPhrase RelativeClause ToClause ToModifier PostParticiple Gerund Dependency ContentClause

appositive-np : Apposition → NP referential
appositive-np (by-relation _ p n) = possessed p n
appositive-np (by-class m n) = common aD m n

personal-np : PersonalRef → NP referential
personal-np = resolve-personal pro fixed

secondary-np : Number → Modifier → Noun count → NP referential
secondary-np n = common (indefinite n)

-- In the neutral order a personal pronoun precedes a separable
-- particle. Demonstratives can be stressed independently.
after-particle : NP referential → Bool
after-particle (pro thisP) = true
after-particle (pro thatP) = true
after-particle (pro theseP) = true
after-particle (pro thoseP) = true
after-particle (pro _) = false
after-particle _ = true

-- The host is complete before the purpose adjunct is attached.
-- An unexpressed phone target is not a dependency.
data PurposeHead : Set where
  home-head : HomeMotion → PurposeHead
  sv-head : PurposeVerb subject-only → PurposeHead
  svo-head : PurposeVerb direct-np → NP referential → PurposeHead

phone-head : Maybe (NP referential) → PurposeHead
phone-head nothing = sv-head (for-purpose (licensed-use callL refl) refl)
phone-head (just y) = svo-head (for-purpose (licensed-use callL refl) refl) y

-- Nonfinite negation belongs to a selected clause, never to a free
-- VP. Keep the two placements of not distinct for reconstruction.
data ToMarker : Set where
  plain-to not-to to-not : ToMarker

data ToForm : Set where
  to-form : ToMarker → Aspect → ToForm

-- Only short to allows the object dependency in "Who did John
-- come to see?". Explicit purpose adjuncts are closed in this fragment.
data PurposeMarker : Gap → Set where
  short-purpose : ∀ {g} → PurposeMarker g
  extended-purpose : PurposeIntro → Polarity → PurposeMarker closed

purpose-to : ∀ {g} → PurposeMarker g → ToMarker
purpose-to short-purpose = plain-to
purpose-to (extended-purpose _ positive) = plain-to
purpose-to (extended-purpose _ negative) = not-to

data IngForm : Set where
  ing-infl : Polarity → IngAspect → IngForm

data IngActor : Set where
  genitive : PersonalRef → IngActor
  objective : PersonalRef → IngActor

data InfinitiveSubject : SubjectKind → Set where
  implicit-subject : InfinitiveSubject referential
  for-subject : ∀ {k} → NP k → InfinitiveSubject k

-- Complement "if" and conditional "if" have different distributions.
data PolarMarker : Set where
  whether ifQ : PolarMarker

data PassiveAgent : Set where
  implicit-agent : PassiveAgent
  by-agent : NP referential → PassiveAgent

-- A VP has an unsatisfied subject of kind k and at most one residual
-- non-subject complement. The indices are a small HPSG-inspired VAL model.
data VP : SubjectKind → Gap → Set where
  unary       : Unary → VP referential closed
  homeward    : HomeMotion → VP referential closed
  -- Share the local referential subject and preserve the head's gap.
  depictive   : ∀ {g} → VP referential g → Secondary → VP referential g
  -- Be here selects a location. In live here it modifies a full VP.
  situated : ∀ {k g} → VP k g → PlaceWord → VP k g
  located : PlaceWord → VP referential closed
  timed : ∀ {k g} → VP k g → TimeWord → VP k g
  -- Temporal adjuncts preserve every outstanding complement. A path
  -- length modifies a motion verb, whereas a price saturates a slot.
  recurring : ∀ {k g} → VP k g → MeasureUnit temporal → VP k g
  lasting : ∀ {k g} → VP k g → SpanForm → Measure temporal → VP k g
  over-distance : (u : Unary) → covers-distance u ≡ true → SpanForm → Measure spatial → VP referential closed
  measure-complement : ∀ {d} → MeasureVerb d → Measure d → VP referential closed
  -- The subject supplies the argument of C. Unlike be, these verbs
  -- have a lexical head for inflection, negation and inversion.
  link-adjective : (v : LinkVerb) → LinkEntry.adjective-use (linkFrame v) ≡ permitted →
                   Adjective → VP referential closed
  link-nominal : (v : LinkVerb) → LinkEntry.nominal-use (linkFrame v) ≡ permitted →
                 NP referential → VP referential closed
  copular     : Adjective → VP referential closed
  copular-np  : NP referential → VP referential closed
  copular-to  : ToClause → VP referential closed
  clause-property : ClauseAdjective → VP eventive closed
  -- The it in an extraposition has no referent and fills no object
  -- gap. A dependency in the delayed clause can still be questioned.
  extrapose-s : ∀ {g} → Extraposition g → VP extraposed g
  extrapose-o : ∀ {g} → ObjectExtraposer → NP extraposed → Extraposition g → VP referential g
  equate-clauses : ToClause → VP eventive closed
  -- An ordinary referential subject with be + V-ing takes the
  -- progressive analysis. An activity description can take a gerund.
  equate-ing : Gerund → VP eventive closed
  -- Possessive have does not alternate with the passive in this sense.
  possess : NP referential → VP referential closed
  possess-gap : VP referential direct-object
  -- An object of the infinitive can be questioned across a motion
  -- verb ("Who did John come to see?"). The gap still needs a binder.
  purpose-vp : ∀ {g} → PurposeHead → PurposeMarker g → Aspect → VP referential g → VP referential g
  compare-to  : Comparison → Adjective → NP referential → VP referential closed
  compare-clause : Comparison → Adjective → NP referential → Tense → VP referential closed
  extent : ∀ {d} → Measure d → (s : Scale d) → absolute-scale s ≡ true → VP referential closed
  difference : ∀ {d} → Measure d → Scale d → Maybe (Standard (NP referential)) → VP referential closed
  graded : Grade → Adjective → VP referential closed
  compare-amount : ∀ {c} → AmountHead → Quantity c → Modifier → Noun c →
                  Standard (NP referential) → VP referential closed
  rain        : VP weather closed
  be-a-problem : VP existential closed
  -- For a separable verb the ordinary order is V NP particle.
  -- Only the alternative V particle NP requires a check on the NP.
  transitive  : Binary → NP referential → VP referential closed
  particle-first : ParticleVerb → (y : NP referential) → after-particle y ≡ true → VP referential closed
  -- The local subject supplies both arguments. No free reflexive NP exists.
  reflexive   : Binary → VP referential closed
  double-object : Transfer alternating → NP referential → NP referential → VP referential closed
  to-dative : ∀ {f} → Transfer f → NP referential → NP referential → VP referential closed
  object-predicate : ObjectPredicator adjective-C → NP referential → Adjective → VP referential closed
  object-tough-to : ∀ {k g} → ObjectPredicator adjective-C → NP referential →
                 ToughAdjective → NonSubject g → InfinitiveSubject k →
                 ToForm → VP k g → VP referential closed
  object-nominal : ObjectPredicator noun-C → NP referential → NP referential → VP referential closed
  -- The NP satisfies the lower subject requirement, independently
  -- of any lower object gap. Only the matrix passive adds infinitival to.
  event-object : ∀ {k g} → (r : EventVerb) → NP k → EventForm r → VP k g → VP referential g
  passive-event : ∀ {k g} → (r : EventVerb) → passivizes (eventFrame r) ≡ true →
                  PassiveAgent → EventForm r → VP k g → VP k g
  -- In "have it fixed" the lower object has already been promoted.
  result-object : (r : EventVerb) → takes-parts (eventFrame r) ≡ true →
                  NP referential → Binary → PassiveAgent → VP referential closed
  object-gap  : Binary → VP referential direct-object
  passive     : Binary → VP referential closed
  passive-by  : Binary → NP referential → VP referential closed
  with-prep   : PrepVerb → NP referential → VP referential closed
  prep-gap    : PrepVerb → VP referential prep-object
  passive-prep : (v : PrepVerb) → prep-passive-use v ≡ permitted → PassiveAgent → VP referential closed
  -- A passive may still have an outstanding prepositional complement.
  admitted-to : NP referential → VP referential closed
  admitted-to-gap : VP referential prep-object

  -- In this fragment selected complements can pass on a non-subject gap.
  -- A relative inside an NP has already bound its own dependency.
  tell-that : ∀ {k g} → NP referential → DeclarativeMarker → NP k → Inflection → VP k g → VP referential g
  declarative-clause : ∀ {k g} → ComplementPredicate finite-that → DeclarativeMarker →
                       NP k → Inflection → VP k g → VP referential g
  -- A polar question must be complete. An embedded wh question binds
  -- its own dependency. Neither passes a gap to the matrix predicate.
  polar-clause : ∀ {k} → ComplementPredicate finite-question → PolarMarker →
                 NP k → Inflection → VP k closed → VP referential closed
  wh-complement : ComplementPredicate finite-question → Inflection → WhBody → VP referential closed
  adverb-clause : ComplementPredicate finite-question → Inflection → AdverbBody → VP referential closed
  how-clause : ComplementPredicate finite-question → (p : FrontDegree) → how-front p ≡ true →
               DegreeBody p → VP referential closed
  controlled-ing : ∀ {g} → ComplementPredicate gerund → IngForm →
                  VP referential g → VP referential g

  independent-ing : (c : ComplementPredicate gerund) → AllowsOvert c →
                 IngActor → IngForm → VP referential closed → VP referential closed

  -- Infinitives preserve outstanding dependencies. A raiser shares the
  -- subject requirement k. A controller supplies a referential argument.
  raise-s-to : ∀ {k g} → SubjectRaiser → ToForm → VP k g → VP k g
  -- Lexical dare also permits a bare complement. It still inflects
  -- and assigns a subject role, unlike auxiliary dare.
  bare-dare : ∀ {g} → Aspect → VP referential g → VP referential g
  control-s-to : ∀ {g} → SubjectController → ToForm → VP referential g → VP referential g
  raise-o-to : ∀ {k g} → ObjectRaiser → NP k → ToForm → VP k g → VP referential g
  ecm-passive-to : ∀ {k g} → ObjectRaiser → PassiveAgent → ToForm → VP k g → VP k g
  control-o-to : ∀ {g} → ObjectController → NP referential → ToForm →
                   VP referential g → VP referential g
  tough-to : ∀ {k g} → ToughAdjective → NonSubject g → InfinitiveSubject k →
               ToForm → VP k g → VP referential closed
  degree-adjective : Degree → Gradable → VP referential closed
  degree-to : Degree → Gradable → ToModifier → VP referential closed
  -- Adjuncts preserve the verb's valence, including an outstanding gap.
  manner : ∀ {k g} → VP k g → Adverb → VP k g
  degree-manner : ∀ {g} → VP referential g → Adverb → AdverbDegree (NP referential) → VP referential g
  with-instrument : ∀ {k g} → VP k g → NP referential → VP k g
  first-place in-class : ∀ {k g} → VP k g → VP k g

-- A preposed predicative complement leaves only the subject and be.
-- An object needs a direct-object gap, a manner modifier a complete VP.
data DegreeBody where
  nominal-predicate : ∀ {p} → nominal-front p ≡ true → NP referential → Tense → DegreeBody p
  adjectival-predicate : ∀ {a} → NP referential → Tense → DegreeBody (howAdj a)
  fronted-object : ∀ {p} → nominal-front p ≡ true → NP referential → Inflection →
                   VP referential direct-object → DegreeBody p
  fronted-manner : ∀ {a} → NP referential → Inflection → VP referential closed → DegreeBody (howAdv a)

-- Recover the ordinary nominal without introducing a recursive NP.
front-nominal : ∀ {A : Set} → (p : FrontDegree) → nominal-front p ≡ true →
                (∀ {c n} → Determiner c n → Modifier → Noun c → A) → A
front-nominal (whatArt oneCount m n) _ build = build aD m n
front-nominal (whatArt manyCount m n) _ build = build barePlural m n
front-nominal (whatArt uncounted m n) _ build = build bareMass m n
front-nominal (howArt a n) _ build = build aD (modified a) n

front-np : (p : FrontDegree) → nominal-front p ≡ true → NP referential
front-np p ok = front-nominal p ok common

data Head : Set where
  lexical linking passive-head : Head

head : ∀ {k g} → VP k g → Head
head (unary favoriteColorV) = linking
head (located _) = linking
head (situated v _) = head v
head (timed v _) = head v
head (recurring v _) = head v
head (lasting v _ _) = head v
head (copular _) = linking
head (copular-np _) = linking
head (copular-to _) = linking
head (clause-property _) = linking
head (extrapose-s _) = linking
head (equate-clauses _) = linking
head (equate-ing _) = linking
head (compare-to _ _ _) = linking
head (compare-clause _ _ _ _) = linking
head (extent _ _ _) = linking
head (difference _ _ _) = linking
head (graded _ _) = linking
head be-a-problem = linking
head (raise-s-to likelyA _ _) = linking
head (control-s-to eagerA _ _) = linking
head (control-s-to readyA _ _) = linking
head (control-s-to ableA _ _) = linking
head (tough-to _ _ _ _ _) = linking
head (degree-adjective _ _) = linking
head (degree-to _ _ _) = linking
head (passive _) = passive-head
head (passive-by _ _) = passive-head
head (passive-prep _ _ _) = passive-head
head (passive-event _ _ _ _ _) = passive-head
head (ecm-passive-to _ _ _ _) = passive-head
head (admitted-to _) = passive-head
head admitted-to-gap = passive-head
head (depictive v _) = head v
head (manner v _) = head v
head (degree-manner v _ _) = head v
head (with-instrument v _) = head v
head (first-place v) = head v
head (in-class v) = head v
head _ = lexical

-- A bare -en modifier omits passive be. The head test excludes
-- perfects and ordinary finite pasts, including intransitive slept.
-- Both forms leave no open object.
data Participle where
  ing-part : ∀ {k} → IngAspect → VP k closed → Participle k
  past-part : (v : VP referential closed) → head v ≡ passive-head → Participle referential

pattern ing-modifier a v = ing-part {referential} a v
pattern past-modifier v e = past-part v e

-- Index by the matrix subject requirement. Only a referential
-- subject can supply the implicit participant of a free adjunct.
data ParticipialClause : SubjectKind → Set where
  shared-part : Polarity → Participle referential → ParticipialClause referential
  absolute-part : ∀ {k l} → NP l → Polarity → Participle l → ParticipialClause k

pre-vp : PreParticiple → VP referential closed
pre-vp p with pre-source p
... | active-ing v = unary v
... | result-en v = unary v
... | passive-en v = passive v

-- Clauses used as S or C cannot pass on an object dependency.
-- The selected, controlled gerund above can still do so.
data Gerund where
  implicit-ing : IngForm → VP referential closed → Gerund
  overt-ing-clause : IngActor → IngForm → VP referential closed → Gerund

-- Nominal infinitives are saturated. In a noun modifier or a degree
-- construction the head can fill either a subject or an object slot.
data ToClause where
  nominal-infinitive : ∀ {k} → InfinitiveSubject k → ToForm → VP k closed → ToClause

data Extraposition where
  delayed-infinitive : ∀ {k g} → ClauseAdjective → InfinitiveSubject k →
               ToForm → VP k g → Extraposition g
  delayed-that : ∀ {k g} → FiniteAdjective → DeclarativeMarker →
                 NP k → Inflection → VP k g → Extraposition g

data ToModifier where
  subject-modifier : ToForm → VP referential closed → ToModifier
  object-modifier : ∀ {k g} → NonSubject g → InfinitiveSubject k → ToForm → VP k g → ToModifier

-- A content clause is saturated. Its marker never binds a dependency.
data ContentClause where
  noun-clause : ∀ {c k} {n : Noun c} → (m : DeclarativeMarker) → licenses-content n m ≡ true →
                NP k → Inflection → VP k closed → ContentClause n

data Dependency where
  subject-site : VP referential closed → Dependency
  object-site : ∀ {k g} → NonSubject g → NP k → VP k g → Dependency

-- The genitive belongs inside the NP. Its head determines agreement
-- even when the question asks for the identity of the possessor.
data WhNominal : Set where
  simple-wh : WhPhrase → WhNominal
  whose : Number → Modifier → Noun count → WhNominal
  amount-wh : ∀ {c} → Modifier → Noun c → WhNominal

-- The head selects both the quantifier and its number.
pattern how-many m n = amount-wh {count} m n
pattern how-much m n = amount-wh {mass} m n

-- Objective whom needs a non-subject site. A fronted PP takes its
-- preposition from the same lexical entry as the stranded variant.
data WhBody where
  wh-site : WhNominal → Dependency → WhBody
  whom-site : ∀ {k g} → NonSubject g → NP k → VP k g → WhBody
  pp-site : PrepVerb → PrepPath → WhNominal → NP referential → WhBody

wh-dependency : WhBody → Dependency
wh-dependency (wh-site _ d) = d
wh-dependency (whom-site e x v) = object-site e x v
wh-dependency (pp-site v _ _ x) = object-site prep x (prep-gap v)

-- A duration or path question leaves the verb's arguments intact.
-- Follow local modifiers without looking through an embedded clause.
adverb-allowed : ∀ {k} → QuestionAdverb → VP k closed → Bool
adverb-allowed whereQ (located _) = false
adverb-allowed whereQ (situated _ _) = false
adverb-allowed whenQ (timed _ _) = false
adverb-allowed howLongQ (lasting _ _ _) = false
adverb-allowed q (situated v _) = adverb-allowed q v
adverb-allowed q (timed v _) = adverb-allowed q v
adverb-allowed q (lasting v _ _) = adverb-allowed q v
adverb-allowed q (recurring v _) = adverb-allowed q v
adverb-allowed q (manner v _) = adverb-allowed q v
adverb-allowed howFarQ (unary u) = covers-distance u
adverb-allowed howFarQ _ = false
adverb-allowed _ _ = true

-- The same body is used in direct, embedded and quoted questions.
-- A predicative question supplies the missing complement of be itself.
data AdverbBody where
  adverb-site : ∀ {k} (q : QuestionAdverb) → NP k → (v : VP k closed) →
                adverb-allowed q v ≡ true → AdverbBody
  be-site : (q : QuestionAdverb) → predicative-adverb q ≡ true → NP referential → AdverbBody

-- An overt marker permits either site. A contact relative needs its
-- own subject and an unfilled object of a verb or preposition.
data RelativeClause where
  marked : ∀ {h} → Relativizer h → Dependency → RelativeClause restrictive h
  contact : ∀ {h k g} → NonSubject g → NP k → VP k g → RelativeClause restrictive h
  -- A local nominal predicate is the missing C of be. No object of
  -- a verb or preposition is missing from this clause.
  predicative : ∀ {h} → DeclarativeMarker → NP referential → RelativeClause restrictive h
  nonrestrictive : (h : HeadClass) → Dependency → RelativeClause supplementary h
  objective-whom : ∀ {u k g} → NonSubject g → NP k → VP k g → RelativeClause u personal
  fronted-pp : ∀ {u} → (h : HeadClass) → PrepVerb → PrepPath → NP referential → RelativeClause u h
  whose-relative : ∀ {u h} → Number → Modifier → Noun count → Dependency → RelativeClause u h
  adverb-relative : ∀ {u k} → RelativeAdverb → NP k → VP k closed → RelativeClause u nonpersonal

-- Compact forms for unnegated complements.
pattern raise-s-with r a v = raise-s-to r (to-form plain-to a) v
pattern control-s-with c a v = control-s-to c (to-form plain-to a) v
pattern control-o-with c y a v = control-o-to c y (to-form plain-to a) v
pattern raise-o-with r y a v = raise-o-to r y (to-form plain-to a) v
pattern passive-ecm r y a v = ecm-passive-to r y (to-form plain-to a) v
pattern tough-with c e s a v = tough-to c e s (to-form plain-to a) v
pattern object-tough r y c e s a v = object-tough-to r y c e s (to-form plain-to a) v
pattern to-clause s a v = nominal-infinitive s (to-form plain-to a) v
pattern delayed-to c s a v = delayed-infinitive c s (to-form plain-to a) v
pattern head-subject a v = subject-modifier (to-form plain-to a) v
pattern head-object e s a v = object-modifier e s (to-form plain-to a) v
pattern gerund-clause c a v = controlled-ing c (ing-infl positive a) v
pattern overt-gerund c ok s a v = independent-ing c ok s (ing-infl positive a) v
pattern bare-ing a v = implicit-ing (ing-infl positive a) v
pattern explicit-ing s a v = overt-ing-clause s (ing-infl positive a) v

-- Short forms for simple questions, whose subjects and overt that relatives.
pattern whose-subject n x v = whose-relative n plain x (subject-site v)
pattern wh-clause c w i d = wh-complement c i (wh-site (simple-wh w) d)
pattern relative d m x i dep = relativized d m x i (marked thatR dep)
pattern age-difference a y = difference (measure twoNum yearU) (age-scale a) y
pattern purpose-of h a v = purpose-vp h short-purpose a v
pattern purpose m a v = purpose-of (sv-head m) a v
pattern that-clause c y i v = declarative-clause c thatC y i v

pattern be-tough a e v = tough-with a e implicit-subject simple-aspect v

pattern degree-with a m = degree-to tooDeg a m
pattern enough-with a m = degree-to enoughDeg a m

be-degree : ∀ {g} → Gradable → VP referential g → VP referential closed
be-degree {closed} a v = degree-with a (head-subject simple-aspect v)
be-degree {direct-object} a v = degree-with a (head-object direct implicit-subject simple-aspect v)
be-degree {prep-object} a v = degree-with a (head-object prep implicit-subject simple-aspect v)

host-vp : PurposeHead → VP referential closed
host-vp (sv-head m) = unary (purpose-unary m)
host-vp (svo-head m y) = transitive (purpose-binary m) y
host-vp (home-head m) = homeward m

-- Both placements consult the same lexical license. A directional
-- home phrase is a complete motion predicate in this fragment.
licensed-host : ∀ {c} → (u : VerbUse c) → (PurposeVerb c → PurposeHead) → Maybe PurposeHead
licensed-host u build with VerbFrame.purpose-use (use-frame u) in ok
... | permitted = just (build (for-purpose u ok))
... | _ = nothing

purpose-host : VP referential closed → Maybe PurposeHead
purpose-host (unary (lexical-sv u)) = licensed-host u sv-head
purpose-host (transitive (lexical-svo u) y) = licensed-host u (λ m → svo-head m y)
purpose-host (homeward m) = just (home-head m)
purpose-host _ = nothing

-- Short forms for simple infinitives.
raise-s : ∀ {k g} → SubjectRaiser → VP k g → VP k g
raise-s r v = raise-s-with r simple-aspect v

control-s : ∀ {g} → SubjectController → VP referential g → VP referential g
control-s c v = control-s-with c simple-aspect v

raise-o : ∀ {k g} → ObjectRaiser → NP k → VP k g → VP referential g
raise-o r y v = raise-o-with r y simple-aspect v

control-o : ∀ {g} → ObjectController → NP referential → VP referential g → VP referential g
control-o c y v = control-o-with c y simple-aspect v

-- Saturation for interpretation only. No syntactic movement is simulated.
fill-delayed : ∀ {g} → NonSubject g → NP referential → Extraposition g → Extraposition closed
fill-gap : ∀ {k g} → NonSubject g → NP referential → VP k g → VP k closed
fill-delayed e x (delayed-infinitive c s b v) = delayed-infinitive c s b (fill-gap e x v)
fill-delayed e x (delayed-that c m y i v) = delayed-that c m y i (fill-gap e x v)

fill-gap e x (extrapose-s c) = extrapose-s (fill-delayed e x c)
fill-gap e x (extrapose-o r y c) = extrapose-o r y (fill-delayed e x c)
fill-gap _ x (object-gap v) = transitive v x
fill-gap _ x possess-gap = possess x
fill-gap e x (purpose-of m a v) = purpose-of m a (fill-gap e x v)
fill-gap _ x (prep-gap v) = with-prep v x
fill-gap _ x admitted-to-gap = admitted-to x
fill-gap e x (tell-that r m y i v) = tell-that r m y i (fill-gap e x v)
fill-gap e x (declarative-clause c m y i v) = declarative-clause c m y i (fill-gap e x v)
fill-gap e x (controlled-ing c a v) = controlled-ing c a (fill-gap e x v)
fill-gap e x (raise-s-to r a v) = raise-s-to r a (fill-gap e x v)
fill-gap e x (bare-dare a v) = bare-dare a (fill-gap e x v)
fill-gap e x (control-s-to c a v) = control-s-to c a (fill-gap e x v)
fill-gap e x (raise-o-to r y a v) = raise-o-to r y a (fill-gap e x v)
fill-gap e x (ecm-passive-to r y a v) = ecm-passive-to r y a (fill-gap e x v)
fill-gap e x (event-object r y a v) = event-object r y a (fill-gap e x v)
fill-gap e x (passive-event r ok y a v) = passive-event r ok y a (fill-gap e x v)
fill-gap e x (control-o-to c y a v) = control-o-to c y a (fill-gap e x v)
fill-gap e x (depictive v d) = depictive (fill-gap e x v) d
fill-gap e x (manner v a) = manner (fill-gap e x v) a
fill-gap e x (degree-manner v a d) = degree-manner (fill-gap e x v) a d
fill-gap e x (with-instrument v y) = with-instrument (fill-gap e x v) y
fill-gap e x (situated v p) = situated (fill-gap e x v) p
fill-gap e x (timed v a) = timed (fill-gap e x v) a
fill-gap e x (recurring v u) = recurring (fill-gap e x v) u
fill-gap e x (lasting v f m) = lasting (fill-gap e x v) f m
fill-gap e x (first-place v) = first-place (fill-gap e x v)
fill-gap e x (in-class v) = in-class (fill-gap e x v)

-- The marker belongs to the cleft clause. Its site is shared with
-- relatives and questions, while the focus is an independent NP.
focus-class : NP referential → HeadClass
focus-class (and-np x y) with focus-class x | focus-class y
... | personal | personal = personal
... | _ | _ = nonpersonal
focus-class (fixed f) = fixed-class f
focus-class (apposed _ _ _) = personal
focus-class (with-content _ _ n _) = head-class n
focus-class (pro itP) = nonpersonal
focus-class (pro thisP) = nonpersonal
focus-class (pro thatP) = nonpersonal
focus-class (pro theseP) = nonpersonal
focus-class (pro thoseP) = nonpersonal
focus-class (pro _) = personal
focus-class (possessed _ n) = head-class n
focus-class (common _ _ n) = head-class n
focus-class (article-noun _ n) = head-class n
focus-class (ranked _ _ n _) = head-class n
focus-class (amount-noun _ _ n) = head-class n
focus-class (pre-modified _ _ n) = head-class n
focus-class (post-modified _ _ n _) = head-class n
focus-class (to-modified _ _ n _) = head-class n
focus-class (with-noun _ _ n _) = head-class n
focus-class (of-noun _ _ n _) = head-class n
focus-class (relative-np {h} _ _ _ _) = h
focus-class (free-relative who _ _) = personal
focus-class (free-relative what _ _) = nonpersonal
focus-class (free-relative (which _ _ n) _ _) = head-class n
focus-class this-one = nonpersonal
focus-class that-one = nonpersonal

-- A subject focus may also take the formal nominative. Pronouns
-- with identical spellings in both cases need only one analysis.
data FocusCase : NP referential → Dependency → Set where
  ordinary-focus : ∀ {x d} → FocusCase x d
  formal-focus : ∀ {p v} → FocusCase (pro p) (subject-site v)

focus-case : ∀ {x d} → FocusCase x d → Case
focus-case ordinary-focus = accusative
focus-case formal-focus = nominative

data CleftMarker (x : NP referential) : Dependency → Set where
  cleft-that : ∀ {d} → CleftMarker x d
  cleft-who : ∀ {d} → focus-class x ≡ personal → CleftMarker x d
  cleft-whom : ∀ {k g} {e : NonSubject g} {y : NP k} {v} →
               focus-class x ≡ personal → CleftMarker x (object-site e y v)
  cleft-zero : ∀ {k g} {e : NonSubject g} {y : NP k} {v} → CleftMarker x (object-site e y v)

-- In "the more I read" the amount can saturate the object position.
-- In "the more I learn" it can modify an already complete VP.
data ScaleClause : Set where
  amount-change : Trend → NP referential → Tense → VP referential direct-object → ScaleClause
  extent-change : Trend → NP referential → Tense → VP referential closed → ScaleClause
  property-change : Adjective → NP referential → Tense → ScaleClause
  manner-change : Adverb → NP referential → Tense → VP referential closed → ScaleClause

scale-tense : ScaleClause → Tense
scale-tense (amount-change _ _ t _) = t
scale-tense (extent-change _ _ t _) = t
scale-tense (property-change _ _ t) = t
scale-tense (manner-change _ _ t _) = t

-- A nominal -ever clause is a free-relative NP. In adjunct position
-- either marker can introduce a participant, circumstance, or degree.
data EverMarker : Set where
  suffix-ever no-matter : EverMarker

data Circumstance : Set where
  timeAdv placeAdv wayAdv : Circumstance

data EverClause : Set where
  nominal-ever : WhPhrase → Inflection → Dependency → EverClause
  adverbial-ever : ∀ {k} → Circumstance → NP k → Inflection → VP k closed → EverClause
  degree-ever : (p : FrontDegree) → how-front p ≡ true → DegreeBody p → EverClause

-- One word order can express a circumstance or indifference to it.
data EverReading : Set where
  by-circumstance : Circumstance → EverReading
  concessive : EverReading

ever-readings : EverMarker → EverClause → List EverReading
ever-readings suffix-ever (adverbial-ever c _ _ _) = by-circumstance c ∷ concessive ∷ []
ever-readings _ _ = concessive ∷ []

-- A quotation has its own subject, inflection and clause type. A wh
-- dependency is bound inside it. A directive addresses the listener.
data Reporter : Set where
  report-say report-ask : Maybe (NP referential) → Reporter
  report-tell : NP referential → Reporter

listener : Reporter → Maybe (NP referential)
listener (report-say y) = y
listener (report-ask y) = y
listener (report-tell y) = just y

data ExclamationMark : Set where
  bang period : ExclamationMark

data Courtesy : Set where
  plain-command please : Courtesy

-- Commands have a silent second-person subject. Its number can
-- surface on a reflexive even when there is no overt addressee.
addressee : Number → Pronoun
addressee singular = youSgP
addressee plural = youPlP

data Command : Set where
  command : Courtesy → Polarity → Number → VP referential closed → Command

data Quotation : Set where
  quote-statement quote-polar : ∀ {k} → NP k → Inflection → VP k closed → Quotation
  quote-adverb : Inflection → AdverbBody → Quotation
  quote-query : Inflection → WhBody → Quotation
  quote-directive : Command → ExclamationMark → Quotation

pattern quote-command p v mark = quote-directive (command p positive singular v) mark

pattern quote-wh w i d = quote-query i (wh-site (simple-wh w) d)

allows-quote : Reporter → Quotation → Bool
allows-quote (report-say _) _ = true
allows-quote (report-ask _) (quote-statement _ _ _) = false
allows-quote (report-tell _) (quote-polar _ _ _) = false
allows-quote (report-tell _) (quote-adverb _ _) = false
allows-quote (report-tell _) (quote-query _ _) = false
allows-quote _ _ = true

data Sentence : Set where
  imperative : Command → Sentence
  clause-relative : ∀ {k} → NP k → VP k closed → Inflection → VP referential closed → Sentence
  direct-speech : NP referential → (r : Reporter) → (q : Quotation) → allows-quote r q ≡ true → Sentence
  with-ever : ∀ {k} → NP k → VP k closed → Maybe Frequency → EverMarker → EverClause → Sentence
  exclamation : (p : FrontDegree) → DegreeBody p → Sentence
  short-exclamation : (p : FrontDegree) → exclamatory-front p ≡ true → Sentence
  adverbial-question : AdverbBody → Sentence
  how-question : (p : FrontDegree) → how-front p ≡ true → DegreeBody p → Sentence
  correlative : ScaleClause → ScaleClause → Sentence
  simple : ∀ {k} → NP k → VP k closed → Sentence
  wh-query : WhBody → Sentence
  frequent : ∀ {k} → Frequency → NP k → VP k closed → Sentence
  cleft : NP referential → Inflection → Dependency → Sentence
  supplemented : ∀ {k} → NP k → VP k closed → ParticipialClause k → Sentence
  -- The main/first clause receives its inflection from ClauseForm.
  -- A second finite clause has its own subject, inflection and closed VP.
  linked : ∀ {k l} → NP k → VP k closed → Connector →
           NP l → Inflection → VP l closed → Sentence

pattern wh w d = wh-query (wh-site (simple-wh w) d)

tough : ∀ {g} → ToughAdjective → NonSubject g → NP referential → VP referential g → Sentence
tough a e x v = simple x (be-tough a e v)

degree : ∀ {g} → Gradable → NP referential → VP referential g → Sentence
degree a x v = simple x (be-degree a v)
