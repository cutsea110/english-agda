{-# OPTIONS --safe #-}
module English.Semantics where

open import Agda.Builtin.List using (List)
open import English.Syntax public
open import English.Clause
open _×_

data Alternative : Set where
  participant-range : WhPhrase → Alternative
  circumstance-range : Circumstance → Alternative
  degree-range : FrontDegree → Alternative

data QuotedAct : Set where
  assertion polar-question wh-question : Inflection → QuotedAct
  directive : Courtesy → QuotedAct

-- A symbolic meaning, not a truth evaluator. Voice is normalized for the
-- explicit-agent example fragment. The generic person is a simplifying
-- placeholder, NOT a complete account of existential/passive semantics.
data Proposition : Set where
  quotation-of : Reporter → Entity → Maybe Entity → QuotedAct → Proposition → Proposition
  free-choice : WhPhrase → Inflection → Proposition → Proposition → Proposition
  across-alternatives : Alternative → List EverReading → Inflection → Proposition → Proposition → Proposition
  first-in-order : Proposition → Proposition
  asked-about : QuestionAdverb → Proposition → Proposition
  asked-predicate : QuestionAdverb → Entity → Proposition
  queried : WhPhrase → Proposition → Proposition
  quantity-inquiry : ∀ {c} → Noun c → Proposition → Proposition
  high-degree degree-inquiry : FrontDegree → Proposition → Proposition
  exclamative-phrase : FrontDegree → Proposition
  frequency-of : Frequency → Proposition → Proposition
  focused : Entity → Inflection → Proposition → Proposition
  apposition : Naming → Entity → Proposition → Proposition → Proposition
  related-to : Entity → Entity → Noun count → Proposition
  noun-content-of : Entity → Inflection → Proposition → Proposition → Proposition
  nominal-link : Entity → Entity → Proposition → Proposition
  circumstance-of : RelativeAdverb → Entity → Proposition → Proposition
  event-comment : Proposition → Inflection → Proposition → Proposition
  supplemental : Entity → Inflection → Proposition → Proposition → Proposition
  restricted : Entity → Inflection → Proposition → Proposition → Proposition
  -- Keep the participle's polarity local. The discourse relation
  -- (time, cause, condition, etc.) is left open.
  circumstance : Polarity → Proposition → Proposition → Proposition
  participle-restriction : Entity → Proposition → Proposition → Proposition
  infinitive-restriction : Entity → Proposition → Proposition → Proposition
  evaluates : ClauseAdjective → Proposition → Proposition
  evaluates-finite : FiniteAdjective → Inflection → Proposition → Proposition
  clause-assessment : ObjectExtraposer → Entity → Proposition → Proposition
  goal-of : Entity → Proposition → Proposition
  named-activity : ActivityNoun → Entity → Proposition
  equates : Proposition → Proposition → Proposition
  toward-home : Proposition → Proposition
  simultaneous : Proposition → Proposition → Proposition
  with-purpose : Proposition → Proposition → Proposition
  owns : Entity → Entity → Proposition
  instrument : Entity → Proposition → Proposition
  possession : Entity → Entity → Proposition → Proposition
  manner-of : Adverb → Proposition → Proposition
  comparison : Comparison → Adjective → Entity → Entity → Proposition
  compared-clause : Comparison → Adjective → Entity → Entity → Tense → Proposition
  repeats-every : MeasureUnit temporal → Proposition → Proposition
  duration-of : Measure temporal → Proposition → Proposition
  distance-of : Measure spatial → Proposition → Proposition
  amount-required : ∀ {d} → MeasureVerb d → Entity → Measure d → Proposition
  extent-of : ∀ {d} → Measure d → Scale d → Entity → Proposition
  difference-of : ∀ {d} → Measure d → Scale d → Entity → Maybe (Standard Entity) → Proposition
  grade-of : Grade → Adjective → Entity → Proposition
  manner-degree : Adverb → AdverbDegree Entity → Proposition → Proposition
  compared-events : Comparison → Adverb → Tense → Proposition → Proposition → Proposition
  ranking : ∀ {n k} → Entity → Rank n k → Adjective → Noun count → Domain → Proposition
  amount-of : ∀ {c} → Entity → Quantity c → Modifier → Noun c → Proposition
  quantity-comparison : ∀ {c} → Quantity c → Modifier → Noun c → Standard Entity →
                        Proposition → Proposition → Proposition
  varying : Trend → Proposition → Proposition
  correlated : Tense → Proposition → Tense → Proposition → Proposition
  connection : Connector → Proposition → Inflection → Proposition → Proposition
  one : Unary → Entity → Proposition
  property : Adjective → Entity → Proposition
  ascription : LinkSense → Proposition → Proposition
  nominal-property : ∀ {c n} → Entity → Determiner c n → Modifier → Noun c → Proposition
  identified-as : Entity → Entity → Proposition
  two : Binary → Entity → Entity → Proposition
  -- Order is agent, recipient, theme in either dative construction.
  three : ∀ {f} → Transfer f → Entity → Entity → Entity → Proposition
  object-property : ObjectPredicator adjective-C → Entity → Entity → Adjective → Proposition
  describes-object : ∀ {c} → ObjectPredicator c → Entity → Entity → Proposition → Proposition
  event : EventVerb → Entity → Proposition → Proposition
  pp : PrepVerb → Entity → Entity → Proposition
  admission : Entity → Entity → Proposition
  raining existing-problem : Proposition
  classroom : Proposition → Proposition
  located-at : Entity → PlaceWord → Proposition
  at-place : PlaceWord → Proposition → Proposition
  at-time : TimeWord → Proposition → Proposition
  informed : Entity → Entity → Inflection → Proposition → Proposition
  reported : ComplementPredicate finite-that → Entity → Inflection → Proposition → Proposition
  inquiry : ComplementPredicate finite-question → Entity → Inflection → Proposition → Proposition
  activity-in : ComplementPredicate gerund → Entity → IngForm → Proposition → Proposition
  negated-event : Proposition → Proposition
  aspectual : Aspect → Proposition → Proposition
  sr : SubjectRaiser → Proposition → Proposition
  sc : SubjectController → Entity → Proposition → Proposition
  orise : ObjectRaiser → Entity → Proposition → Proposition
  oc : ObjectController → Entity → Entity → Proposition → Proposition
  measured : Degree → Gradable → Entity → Proposition
  measured-for : Degree → Gradable → Entity → Proposition → Proposition
  nominal-restriction : Proposition → Proposition → Proposition
  scaled-nominal : Entity → ArticleDegree Entity → Noun count → Proposition

pattern activity c x a p = activity-in c x (ing-infl positive a) p
pattern age-distance a x y = difference-of (measure twoNum yearU) (age-scale a) x y
pattern excessive a x p = measured-for tooDeg a x p
pattern sufficient a x p = measured-for enoughDeg a x p

pattern difficulty a p = evaluates (toughClause a) p
pattern object-description v x y p = describes-object {noun-C} v x y p
pattern object-assessment v x y p = describes-object {adjective-C} v x y p

-- Preserve the force and verbal features. Do-support and word order
-- leave no trace in the proposition.
-- A short exclamation has no unspoken tense or invented subject.
data Force : Set where
  finite-force : Mood → Inflection → Force
  exclamative : Maybe Inflection → Force
  imperative-force : Courtesy → Force

record ClauseMeaning : Set where
  constructor message
  field
    force : Force
    proposition : Proposition

pattern clause-meaning m i p = message (finite-force m i) p

-- A second judgment, deliberately NOT a condition on Sentence construction.
-- It represents the default literal reading in this finite ontology.
audience : Maybe Entity → Set
audience nothing = ⊤
audience (just y) = Meets y (snd (objectControlFrame tellV))

-- The temporal reading uses a time interval or an event. Where can
-- also locate the relative situation at a physical object.
circumstance-target : RelativeAdverb → Entity → Set
circumstance-target whereR x = Meets x (arg location physical)
circumstance-target whenR timeE = ⊤
circumstance-target whenR eventE = ⊤
circumstance-target whenR (unitE {temporal} _) = ⊤
circumstance-target whenR _ = ⊥

Appropriate : Proposition → Set
Appropriate (quotation-of _ x y _ p) = Meets x (complementFrame sayV) × audience y × Appropriate p
Appropriate (free-choice _ _ condition p) = Appropriate condition × Appropriate p
Appropriate (across-alternatives _ _ _ condition p) = Appropriate condition × Appropriate p
Appropriate (first-in-order p) = Appropriate p
Appropriate (asked-about _ p) = Appropriate p
Appropriate (asked-predicate _ _) = ⊤
Appropriate (queried w p) = Appropriate p
Appropriate (quantity-inquiry _ p) = Appropriate p
Appropriate (high-degree _ p) = Appropriate p
Appropriate (degree-inquiry _ p) = Appropriate p
Appropriate (exclamative-phrase _) = ⊤
Appropriate (frequency-of _ p) = Appropriate p
Appropriate (focused _ _ p) = Appropriate p
Appropriate (apposition _ _ description′ p) = Appropriate description′ × Appropriate p
Appropriate (related-to x owner n) = Meets x (nounFrame n) × Meets owner (fst possessionFrame)
Appropriate (noun-content-of _ _ body′ p) = Appropriate body′ × Appropriate p
Appropriate (nominal-link _ _ p) = Appropriate p
Appropriate (circumstance-of a x p) = circumstance-target a x × Appropriate p
Appropriate (event-comment p _ q) = Appropriate p × Appropriate q
Appropriate (supplemental _ _ q p) = Appropriate q × Appropriate p
Appropriate (restricted x i condition p) = Appropriate condition × Appropriate p
Appropriate (circumstance _ condition p) = Appropriate condition × Appropriate p
Appropriate (participle-restriction _ condition p) = Appropriate condition × Appropriate p
Appropriate (infinitive-restriction _ condition p) = Appropriate condition × Appropriate p
Appropriate (evaluates _ p) = Appropriate p
Appropriate (evaluates-finite _ _ p) = Appropriate p
Appropriate (clause-assessment r x p) =
  Meets x (fst (objectPredicateFrame (extraposer-verb r))) × Appropriate p
Appropriate (goal-of _ p) = Appropriate p
Appropriate (named-activity _ x) = Meets x (fst possessionFrame)
Appropriate (equates p q) = Appropriate p × Appropriate q
Appropriate (toward-home p) = Appropriate p
Appropriate (nominal-restriction p q) = Appropriate p × Appropriate q
Appropriate (simultaneous p q) = Appropriate p × Appropriate q
Appropriate (with-purpose p q) = Appropriate p × Appropriate q
Appropriate (owns x y) = Meets x (fst possessionFrame) × Meets y (snd possessionFrame)
Appropriate (instrument y p) = Meets y instrumentFrame × Appropriate p
Appropriate (possession x y p) =
  Meets x (fst possessionFrame) × Meets y (snd possessionFrame) × Appropriate p
Appropriate (manner-of _ p) = Appropriate p
Appropriate (comparison _ a x y) = Meets x (adjectiveFrame a) × Meets y (adjectiveFrame a)
Appropriate (compared-clause _ a x y _) = Meets x (adjectiveFrame a) × Meets y (adjectiveFrame a)
Appropriate (repeats-every _ p) = Appropriate p
Appropriate (duration-of _ p) = Appropriate p
Appropriate (distance-of _ p) = Appropriate p
Appropriate (amount-required r x _) = Meets x (measureFrame r)
Appropriate (extent-of _ s x) = Meets x (adjectiveFrame (scale-adjective s))
Appropriate (difference-of _ s x nothing) = Meets x (adjectiveFrame (scale-adjective s))
Appropriate (difference-of _ s x (just (nominal-standard y))) = Appropriate (comparison greater (scale-adjective s) x y)
Appropriate (difference-of _ s x (just (clause-standard y t))) = Appropriate (compared-clause greater (scale-adjective s) x y t)
Appropriate (grade-of _ a x) = Meets x (adjectiveFrame a)
Appropriate (manner-degree _ _ p) = Appropriate p
Appropriate (compared-events _ _ _ p q) = Appropriate p × Appropriate q
Appropriate (ranking x _ a n _) = Meets x (nounFrame n) × Meets x (adjectiveFrame a)
Appropriate (amount-of x _ plain n) = Meets x (nounFrame n)
Appropriate (amount-of x _ (modified a) n) = Meets x (nounFrame n) × Meets x (adjectiveFrame a)
Appropriate (quantity-comparison _ _ _ _ p q) = Appropriate p × Appropriate q
Appropriate (varying _ p) = Appropriate p
Appropriate (correlated _ p _ q) = Appropriate p × Appropriate q
Appropriate (connection _ p _ q) = Appropriate p × Appropriate q
Appropriate (one v x) = Meets x (unaryFrame v)
Appropriate (ascription _ p) = Appropriate p
Appropriate (property a x) = Meets x (adjectiveFrame a)
Appropriate (nominal-property x _ plain n) = Meets x (nounFrame n)
Appropriate (nominal-property x _ (modified a) n) = Meets x (nounFrame n) × Meets x (adjectiveFrame a)
Appropriate (identified-as _ _) = ⊤
Appropriate (two v x y) = Meets x (fst (binaryFrame v)) × Meets y (snd (binaryFrame v))
Appropriate (three v x y z) = Appropriate (two (transfer v) x z) × Meets y (recipientFrame v)
Appropriate (object-property v x y a) =
  Meets x (fst (objectPredicateFrame v)) × Meets y (snd (objectPredicateFrame v)) ×
  Appropriate (property a y)
Appropriate (describes-object v x y p) =
  Meets x (fst (objectPredicateFrame v)) × Meets y (snd (objectPredicateFrame v)) × Appropriate p
Appropriate (event r x p) = Meets x (initiator (eventFrame r)) × Appropriate p
Appropriate (pp v x y) = Meets x (fst (prepFrame v)) × Meets y (snd (prepFrame v))
Appropriate (admission x y) = Meets x (arg patient animate) × Meets y (arg goal physical)
Appropriate raining = ⊤
Appropriate (classroom p) = Appropriate p
Appropriate (reported c x i p) = Meets x (complementFrame c) × Appropriate p
Appropriate (inquiry c x i p) = Meets x (complementFrame c) × Appropriate p
Appropriate (negated-event p) = Appropriate p
Appropriate (activity-in c x a p) = Meets x (complementFrame c) × Appropriate p
Appropriate (aspectual a p) = Appropriate p
Appropriate existing-problem = ⊤
Appropriate (sr r p) = Appropriate p
Appropriate (sc c x p) = Meets x (subjectControlFrame c) × Appropriate p
Appropriate (orise r x p) = Meets x (objectRaisingFrame r) × Appropriate p
Appropriate (located-at _ _) = ⊤
Appropriate (at-place _ p) = Appropriate p
Appropriate (at-time _ p) = Appropriate p
Appropriate (informed x y _ p) =
  Meets x (fst (objectControlFrame tellV)) × Meets y (snd (objectControlFrame tellV)) × Appropriate p
Appropriate (oc c x y p) =
  Meets x (fst (objectControlFrame c)) × Meets y (snd (objectControlFrame c)) × Appropriate p
Appropriate (measured _ a x) = Meets x (adjectiveFrame a)
Appropriate (measured-for _ a x p) = Meets x (adjectiveFrame a) × Appropriate p
Appropriate (scaled-nominal x (soArt a) n) = Meets x (nounFrame n) × Meets x (adjectiveFrame a)
Appropriate (scaled-nominal x (tooArt a) n) = Meets x (nounFrame n) × Meets x (adjectiveFrame a)
Appropriate (scaled-nominal x (asArt a y) n) =
  Meets x (nounFrame n) × Meets x (adjectiveFrame a) × Meets y (adjectiveFrame a)
Appropriate (scaled-nominal x (noLessArt y) n) = Meets x (nounFrame n) × Meets y (nounFrame n)

Context : Set
Context = Pronoun → Entity

fixed-entity : Fixed → Entity
fixed-entity johnName = johnE
fixed-entity maryName = maryE
fixed-entity benName = benE
fixed-entity tomName = tomE
fixed-entity patName = patE
fixed-entity colorRed = redE

-- In "my hobby is reading books", the possessor supplies the reader.
default-actor : Proposition → Entity
default-actor (named-activity _ x) = x
default-actor _ = personE

-- Representatives for role and selection checks. English.Scope binds quantified NPs.
noun-entity : ∀ {c} → Noun c → Entity
noun-entity (unitN u) = unitE u
noun-entity officeN = officeE
noun-entity streetN = streetE
noun-entity singerN = singerE
noun-entity partyN = partyE
noun-entity bookN = bookE
noun-entity problemN = problemE
noun-entity appleN = appleE
noun-entity computerN = computerE
noun-entity chairN = chairE
noun-entity hospitalN = hospitalE
noun-entity dentistN = dentistE
noun-entity personN = personE
noun-entity thingN = thingE
noun-entity manN = manE
noun-entity boyN = boyE
noun-entity treeN = treeE
noun-entity flowerN = flowerE
noun-entity studentN = studentE
noun-entity teacherN = teacherE
noun-entity penN = penE
noun-entity goalN = goalE
noun-entity telescopeN = telescopeE
noun-entity riverN = riverE
noun-entity deerN = deerE
noun-entity throneN = throneE
noun-entity castleN = castleE
noun-entity waterN = waterE
noun-entity weatherN = weatherE
noun-entity timeN = timeE
noun-entity houseN = houseE
noun-entity roofN = roofE
noun-entity eventN = eventE
noun-entity friendN = friendE
noun-entity brotherN = brotherE
noun-entity sisterN = sisterE
noun-entity factN = factE
noun-entity ideaN = ideaE
noun-entity newsN = newsE
noun-entity scientistN = scientistE

-- Interpret each NP once. A modifier contributes its restriction at
-- the predicate that assigns the argument its role. Voice and dative
-- alternation use the same canonical ordering of these restrictions.
representative : WhPhrase → Entity
representative who = personE
representative what = thingE
representative (which _ _ n) = noun-entity n

data NPMeaning : SubjectKind → Set where
  ordinary : Entity → NPMeaning referential
  conjoined : NPMeaning referential → NPMeaning referential → NPMeaning referential
  free-denotation : WhPhrase → Inflection → Proposition → NPMeaning referential
  appositive : Naming → Entity → Proposition → NPMeaning referential
  informed-noun : Entity → Inflection → Proposition → NPMeaning referential
  associated : Entity → NPMeaning referential → NPMeaning referential
  qualified : RelativeUse → NPMeaning referential → Inflection → Proposition → NPMeaning referential
  part-qualified : Entity → Proposition → NPMeaning referential
  -- The containing predicate may supply an implicit reader, etc.
  restricted-noun : Entity → Proposition → NPMeaning referential
  scaled : Entity → ArticleDegree Entity → Noun count → NPMeaning referential
  to-qualified : Entity → (Entity → Proposition) → NPMeaning referential
  clause-value : Proposition → NPMeaning eventive
  owned : Entity → Entity → NPMeaning referential
  possessing : Entity → NPMeaning referential → NPMeaning referential
  weather-it : NPMeaning weather
  placeholder : NPMeaning extraposed
  existential-there : NPMeaning existential

referent : NPMeaning referential → Entity
referent (ordinary x) = x
referent (conjoined x y) = groupE (referent x) (referent y)
referent (restricted-noun x _) = x
referent (scaled x _ _) = x
referent (free-denotation w _ _) = representative w
referent (appositive _ x _) = x
referent (informed-noun x _ _) = x
referent (associated x _) = x
referent (qualified _ x _ _) = referent x
referent (part-qualified x _) = x
referent (to-qualified x _) = x
referent (owned x _) = x
referent (possessing x _) = x

add-modifiers : NPMeaning referential → Proposition → Proposition
add-modifiers (ordinary _) p = p
add-modifiers (conjoined x y) p = add-modifiers x (add-modifiers y p)
add-modifiers (restricted-noun _ condition) p = nominal-restriction condition p
add-modifiers (scaled x d n) p = nominal-restriction (scaled-nominal x d n) p
add-modifiers (free-denotation w i condition) p = free-choice w i condition p
add-modifiers (appositive a x d) p = apposition a x d p
add-modifiers (informed-noun x i q) p = noun-content-of x i q p
add-modifiers (associated x y) p = add-modifiers y (nominal-link x (referent y) p)
add-modifiers (qualified restrictive x i q) p = add-modifiers x (restricted (referent x) i q p)
add-modifiers (qualified supplementary x i q) p = add-modifiers x (supplemental (referent x) i q p)
add-modifiers (part-qualified x condition) p = participle-restriction x condition p
add-modifiers (to-qualified x condition) p = infinitive-restriction x (condition personE) p
add-modifiers (owned x owner) p = possession owner x p
add-modifiers (possessing x y) p = add-modifiers y (possession x (referent y) p)

-- In the possessive reading of "have a book to read", the possessor
-- supplies the default subject. A for-phrase overrides that default.
possess-meaning : NPMeaning referential → NPMeaning referential → Proposition
possess-meaning x (to-qualified y condition) = add-modifiers x
  (infinitive-restriction y (condition (referent x)) (owns (referent x) y))
possess-meaning x y = add-modifiers x (add-modifiers y (owns (referent x) (referent y)))

-- The filler follows the gap independently of the local subject.
Filler : Gap → Set
Filler closed = ⊤
Filler direct-object = NPMeaning referential
Filler prep-object = NPMeaning referential

supply : ∀ {g} → NonSubject g → NPMeaning referential → Filler g
supply direct x = x
supply prep x = x

nonfinite-meaning : Aspect → Proposition → Proposition
nonfinite-meaning simple-aspect p = p
nonfinite-meaning a p = aspectual a p

infinitive-meaning : Aspect → Proposition → Proposition
infinitive-meaning = nonfinite-meaning

-- Both positions of not negate the lower event including its aspect.
marked-meaning : ToForm → Proposition → Proposition
marked-meaning (to-form plain-to a) p = infinitive-meaning a p
marked-meaning (to-form not-to a) p = negated-event (infinitive-meaning a p)
marked-meaning (to-form to-not a) p = negated-event (infinitive-meaning a p)

ing-meaning : IngForm → Proposition → Proposition
ing-meaning (ing-infl positive a) p = nonfinite-meaning (ing-aspect a) p
ing-meaning (ing-infl negative a) p = negated-event (nonfinite-meaning (ing-aspect a) p)

event-meaning : ∀ {r} → EventForm r → NPMeaning referential → Proposition → Proposition
event-meaning {r} whole x p = add-modifiers x (event r (referent x) p)
event-meaning {r} (ongoing _) x p = add-modifiers x (event r (referent x) (aspectual progressive p))

pre-meaning : Entity → PreParticiple → Proposition
pre-meaning x p with pre-source p
... | active-ing v = one v x
... | result-en v = one v x
... | passive-en v = two v personE x

secondary-meaning : Entity → Secondary → Proposition
secondary-meaning x (secondary-adj a _) = property a x
secondary-meaning x (secondary-noun num m n) = nominal-property x (indefinite num) m n

module Evaluation (ρ : Context) where
  personal-entity : PersonalRef → Entity
  personal-entity = resolve-personal ρ fixed-entity

  -- The noun predicates something of the named individual, rather
  -- than introducing a second individual with the noun's default value.
  description-of : Entity → Apposition → Proposition
  description-of x (by-relation _ p n) = related-to x (personal-entity p) n
  description-of x (by-class m n) = nominal-property x aD m n

  ing-actor : IngActor → Entity
  ing-actor (genitive p) = personal-entity p
  ing-actor (objective p) = personal-entity p

  private
    path-target : PrepPath → NPMeaning referential → NPMeaning referential
    path-target simple-path x = x
    path-target (via-noun n) x = associated (noun-entity n) x

    restrict-noun : ∀ {c} → Modifier → Noun c → Proposition → Proposition
    restrict-noun plain n p = p
    restrict-noun (modified a) n p = nominal-restriction (property a (noun-entity n)) p

    -- The question ranges over a possessor, while the head noun
    -- supplies the participant in the predicate. As in a whose relative,
    -- the link can express kinship or another association.
    whose-content : Entity → Modifier → Noun count → Proposition → Proposition
    whose-content x m n p = nominal-link (noun-entity n) x (restrict-noun m n p)

    ask-nominal : WhNominal → (NPMeaning referential → Proposition) → Proposition
    ask-nominal (simple-wh w) f = queried w (f (ordinary (representative w)))
    ask-nominal (whose _ m n) f = queried who (whose-content personE m n (f (ordinary (noun-entity n))))
    ask-nominal (amount-wh m n) f = quantity-inquiry n (restrict-noun m n (f (ordinary (noun-entity n))))

    prepositional : PrepVerb → NPMeaning referential → NPMeaning referential → Proposition
    prepositional v x y = add-modifiers x (add-modifiers y (pp v (referent x) (referent y)))

  standard-value : Standard (NP referential) → Standard Entity
  manner-value : AdverbDegree (NP referential) → AdverbDegree Entity
  scale-value : ArticleDegree (NP referential) → ArticleDegree Entity
  denote : ∀ {k} → NP k → NPMeaning k
  body : NPMeaning referential → Dependency → Proposition
  wh-content : WhBody → Proposition
  adverb-content : AdverbBody → Proposition
  degree-content : (p : FrontDegree) → DegreeBody p → Proposition
  antecedent-value : ∀ {u h} → Antecedent (NP referential) u h → NPMeaning referential
  relative-body : ∀ {u h} → NPMeaning referential → RelativeClause u h → Proposition
  actor : ∀ {k} → InfinitiveSubject k → Entity → NPMeaning k
  agent-of : PassiveAgent → NPMeaning referential
  to-meaning : ToClause → Proposition
  delayed-meaning : ∀ {g} → Entity → Extraposition g → Filler g → Proposition
  gerund-meaning : Entity → Gerund → Proposition
  modifier-meaning : NPMeaning referential → ToModifier → Entity → Proposition
  participle-value : ∀ {k} → NPMeaning k → Participle k → Proposition
  participle-meaning : Entity → PostParticiple → Proposition
  read-vp : ∀ {k g} → NPMeaning k → VP k g → Filler g → Proposition

  standard-value (nominal-standard y) = nominal-standard (referent (denote y))
  standard-value (clause-standard y t) = clause-standard (referent (denote y)) t

  manner-value adverb-comparative = adverb-comparative
  manner-value adverb-superlative = adverb-superlative
  manner-value (adverb-standard c y) = adverb-standard c (standard-value y)

  scale-value (soArt a) = soArt a
  scale-value (tooArt a) = tooArt a
  scale-value (asArt a y) = asArt a (referent (denote y))
  scale-value (noLessArt y) = noLessArt (referent (denote y))

  denote (and-np x y) = conjoined (denote x) (denote y)
  denote (fixed n) = ordinary (fixed-entity n)
  denote (apposed f _ a) = appositive (apposition-order a) x (description-of x a)
    where x = fixed-entity f
  denote (with-content _ _ n (noun-clause _ _ y i v)) =
    informed-noun (noun-entity n) i (read-vp (denote y) v tt)
  denote (possessed p n) = owned (noun-entity n) (personal-entity p)
  denote (common _ _ noun) = ordinary (noun-entity noun)
  denote this-one = ordinary (ρ thisP)
  denote that-one = ordinary (ρ thatP)
  denote (ranked r a n d) = restricted-noun x (ranking x r a n d)
    where x = noun-entity n
  denote (amount-noun q m n) = restricted-noun x (amount-of x q m n)
    where x = noun-entity n
  denote (article-noun d n) = scaled (noun-entity n) (scale-value d) n
  denote (with-noun _ _ n y) = possessing (noun-entity n) (denote y)
  denote (pro p) = ordinary (ρ p)
  denote it = weather-it
  denote anticipatory-it = placeholder
  denote there = existential-there
  denote (free-relative w i d) = free-denotation w i (body (ordinary (representative w)) d)
  denote (of-noun _ _ n y) = associated (noun-entity n) (denote y)
  denote (relative-np u a i r) = qualified u x i (relative-body (ordinary (referent x)) r)
    where x = antecedent-value a
  denote (to-subject c) = clause-value (to-meaning c)
  denote (ing-subject g) = clause-value (gerund-meaning personE g)
  denote (activity-name p n) = clause-value (named-activity n (personal-entity p))
  denote (to-modified _ _ n m) = to-qualified x (modifier-meaning (ordinary x) m)
    where x = noun-entity n
  denote (pre-modified _ p n) = part-qualified x (pre-meaning x p)
    where x = noun-entity n
  denote (post-modified _ _ n p) = part-qualified x (participle-meaning x p)
    where x = noun-entity n

  participle-value x (ing-part a v) = nonfinite-meaning (ing-aspect a) (read-vp x v tt)
  participle-value x (past-part v _) = read-vp x v tt

  participle-meaning x = participle-value (ordinary x)

  actor implicit-subject x = ordinary x
  actor (for-subject y) _ = denote y

  agent-of implicit-agent = ordinary personE
  agent-of (by-agent y) = denote y

  to-meaning (nominal-infinitive s a v) = marked-meaning a (read-vp (actor s personE) v tt)

  delayed-meaning x (delayed-infinitive c s a v) z =
    evaluates c (marked-meaning a (read-vp (actor s x) v z))
  delayed-meaning _ (delayed-that c _ y i v) z =
    evaluates-finite c i (read-vp (denote y) v z)

  gerund-meaning x (implicit-ing a v) = ing-meaning a (read-vp (ordinary x) v tt)
  gerund-meaning _ (overt-ing-clause s a v) =
    ing-meaning a (read-vp (ordinary (ing-actor s)) v tt)

  modifier-meaning x (subject-modifier a v) _ = marked-meaning a (read-vp x v tt)
  modifier-meaning x (object-modifier e s a v) y =
    marked-meaning a (read-vp (actor s y) v (supply e x))

  body x (subject-site v) = read-vp x v tt
  body x (object-site e y v) = read-vp (denote y) v (supply e x)

  antecedent-value (common-head _ _ n) = ordinary (noun-entity n)
  antecedent-value (of-head _ _ n y) = associated (noun-entity n) (denote y)
  antecedent-value (name-head f) = ordinary (fixed-entity f)

  relative-body x (marked _ d) = body x d
  relative-body x (contact e y v) = body x (object-site e y v)
  relative-body x (nonrestrictive _ d) = body x d
  relative-body x (objective-whom e y v) = body x (object-site e y v)
  relative-body x (predicative _ y) =
    add-modifiers (denote y) (identified-as (referent (denote y)) (referent x))
  relative-body x (fronted-pp _ v p y) = prepositional v (denote y) (path-target p x)
  relative-body x (whose-relative _ m n d) =
    whose-content (referent x) m n (body (ordinary (noun-entity n)) d)
  relative-body x (adverb-relative a y v) = circumstance-of a (referent x) (read-vp (denote y) v tt)

  adverb-content (adverb-site q x v _) = asked-about q (read-vp (denote x) v tt)
  adverb-content (be-site q _ x) = add-modifiers (denote x) (asked-predicate q (referent (denote x)))

  wh-meaning : WhPhrase → Dependency → Proposition
  wh-meaning w d = ask-nominal (simple-wh w) (λ x → body x d)

  wh-content (wh-site w d) = ask-nominal w (λ x → body x d)
  wh-content (whom-site e y v) = queried who (body (ordinary personE) (object-site e y v))
  wh-content (pp-site v p w y) = ask-nominal w (λ x → prepositional v (denote y) (path-target p x))

  host-event : PurposeHead → Entity → Proposition
  host-event (home-head m) s = toward-home (one (home-verb m) s)
  host-event (sv-head m) s = one (purpose-unary m) s
  host-event (svo-head m y) s =
    add-modifiers (denote y) (two (purpose-binary m) s (referent (denote y)))

  private
    -- A predicate nominal describes its bearer. A modifying clause or
    -- with-phrase therefore applies to that same participant.
    describe : Entity → NP referential → Proposition
    describe x (common d m n) = nominal-property x d m n
    describe x (ranked r a n d) = ranking x r a n d
    describe x (amount-noun q m n) = amount-of x q m n
    describe x (article-noun d n) = scaled-nominal x (scale-value d) n
    describe x (with-noun d m n y) =
      add-modifiers (possessing x (denote y)) (nominal-property x d m n)
    describe x (free-relative w i d) =
      free-choice w i (body (ordinary (representative w)) d) (identified-as x (representative w))
    describe x (with-content d m n (noun-clause _ _ y i v)) =
      noun-content-of x i (read-vp (denote y) v tt) (nominal-property x d m n)
    describe x y@(and-np _ _) =
      add-modifiers (denote y) (identified-as x (referent (denote y)))
    describe x y@(apposed _ _ _) =
      add-modifiers (denote y) (identified-as x (referent (denote y)))
    describe x (of-noun d m n y) =
      add-modifiers (associated x (denote y)) (nominal-property x d m n)
    describe x (relative-np u a i r) =
      add-modifiers (qualified u (base a) i (relative-body (ordinary x) r)) (property-of a)
      where
      base : ∀ {u h} → Antecedent (NP referential) u h → NPMeaning referential
      base (of-head _ _ _ y) = associated x (denote y)
      base _ = ordinary x
      property-of : ∀ {u h} → Antecedent (NP referential) u h → Proposition
      property-of (common-head d m n) = nominal-property x d m n
      property-of (of-head d m n _) = nominal-property x d m n
      property-of (name-head f) = identified-as x (fixed-entity f)
    describe x (to-modified d m n r) =
      infinitive-restriction x (modifier-meaning (ordinary x) r personE) (nominal-property x d m n)
    describe x (pre-modified d p n) =
      participle-restriction x (pre-meaning x p) (nominal-property x d plain n)
    describe x (post-modified d m n p) =
      participle-restriction x (participle-meaning x p) (nominal-property x d m n)
    describe x y = identified-as x (referent (denote y))

    standard-subject : Standard (NP referential) → NPMeaning referential
    standard-subject (nominal-standard y) = denote y
    standard-subject (clause-standard y _) = denote y

    -- Both sides of a quantity comparison share the verb and nominal
    -- restriction. The two subjects independently fill the first role.
    amount-event : AmountHead → NPMeaning referential → Entity → Proposition
    amount-event possessed-amount x y = add-modifiers x (owns (referent x) y)
    amount-event (object-amount v) x y = add-modifiers x (two v (referent x) y)

    binary : Binary → NPMeaning referential → NPMeaning referential → Proposition
    binary v x y = add-modifiers x (add-modifiers y (two v (referent x) (referent y)))

    dative : ∀ {f} → Transfer f → NPMeaning referential → NPMeaning referential →
             NPMeaning referential → Proposition
    dative v x y z =
      add-modifiers x (add-modifiers y (add-modifiers z
        (three v (referent x) (referent y) (referent z))))

    admitted : NPMeaning referential → NPMeaning referential → Proposition
    admitted x y = add-modifiers x (add-modifiers y (admission (referent x) (referent y)))

  degree-content p (nominal-predicate ok x _) =
    add-modifiers (denote x) (front-nominal p ok (nominal-property (referent (denote x))))
  degree-content (howAdj a) (adjectival-predicate x _) =
    add-modifiers (denote x) (property a (referent (denote x)))
  degree-content p (fronted-object ok x _ v) = read-vp (denote x) v (front-nominal p ok (λ _ _ n → ordinary (noun-entity n)))
  degree-content (howAdv a) (fronted-manner x _ v) = manner-of a (read-vp (denote x) v tt)

  read-vp x (unary v) _ = add-modifiers x (one v (referent x))
  read-vp x (homeward m) _ = add-modifiers x (toward-home (one (home-verb m) (referent x)))
  read-vp x (depictive v d) z = simultaneous (read-vp x v z) (secondary-meaning (referent x) d)
  read-vp x (possess y) _ = possess-meaning x (denote y)
  read-vp x possess-gap y = possess-meaning x y
  read-vp x (located p) _ = add-modifiers x (located-at (referent x) p)
  read-vp x (situated v p) z = at-place p (read-vp x v z)
  read-vp x (timed v w) z = at-time w (read-vp x v z)
  read-vp x (recurring v u) z = repeats-every u (read-vp x v z)
  read-vp x (lasting v _ m) z = duration-of m (read-vp x v z)
  read-vp x (over-distance u _ _ m) _ = distance-of m (add-modifiers x (one u (referent x)))
  read-vp x (measure-complement r m) _ = add-modifiers x (amount-required r (referent x) m)
  read-vp x (purpose-vp m p a v) z = add-modifiers x
    (with-purpose (host-event m (referent x))
      (marked-meaning (to-form (purpose-to p) a) (read-vp (ordinary (referent x)) v z)))
  read-vp x (link-adjective v _ a) _ =
    add-modifiers x (ascription (LinkEntry.sense (linkFrame v)) (property a (referent x)))
  read-vp x (link-nominal v _ y) _ =
    add-modifiers x (ascription (LinkEntry.sense (linkFrame v)) (describe (referent x) y))
  read-vp x (copular a) _ = add-modifiers x (property a (referent x))
  read-vp x (copular-np y) _ = add-modifiers x (describe (referent x) y)
  read-vp x (copular-to c) _ = add-modifiers x (goal-of (referent x) (to-meaning c))
  read-vp (clause-value p) (clause-property a) _ = evaluates a p
  read-vp placeholder (extrapose-s c) z = delayed-meaning personE c z
  read-vp x (extrapose-o r _ c) z =
    let fallback = implicit-actor (extraposer-verb r) (referent x) personE
    in add-modifiers x (clause-assessment r (referent x) (delayed-meaning fallback c z))
  read-vp (clause-value p) (equate-clauses c) _ = equates p (to-meaning c)
  read-vp (clause-value p) (equate-ing g) _ = equates p (gerund-meaning (default-actor p) g)
  read-vp x (compare-clause c a y t) _ =
    add-modifiers x (add-modifiers (denote y) (compared-clause c a (referent x) (referent (denote y)) t))
  read-vp x (extent m s _) _ = add-modifiers x (extent-of m s (referent x))
  read-vp x (difference m s nothing) _ = add-modifiers x (difference-of m s (referent x) nothing)
  read-vp x (difference m s (just y)) _ =
    add-modifiers x (add-modifiers (standard-subject y) (difference-of m s (referent x) (just (standard-value y))))
  read-vp x (graded g a) _ = add-modifiers x (grade-of g a (referent x))
  read-vp x (compare-amount h q m n y) _ = quantity-comparison q m n (standard-value y)
    (amount-event h x (noun-entity n)) (amount-event h (standard-subject y) (noun-entity n))
  read-vp x (compare-to c a y) _ =
    add-modifiers x (add-modifiers (denote y) (comparison c a (referent x) (referent (denote y))))
  read-vp weather-it rain _ = raining
  read-vp existential-there be-a-problem _ = existing-problem
  read-vp x (transitive v y) _ = binary v x (denote y)
  read-vp x (particle-first v y _) _ = binary (phrasal v) x (denote y)
  read-vp x (reflexive v) _ = add-modifiers x (two v (referent x) (referent x))
  read-vp x (double-object v y z) _ = dative v x (denote y) (denote z)
  read-vp x (to-dative v z y) _ = dative v x (denote y) (denote z)
  read-vp x (object-predicate v y a) _ =
    add-modifiers x (add-modifiers (denote y) (object-property v (referent x) (referent (denote y)) a))
  read-vp x (object-tough-to v y a e s b w) _ =
    let target = denote y
        fallback = implicit-actor v (referent x) personE
        p = difficulty a (marked-meaning b (read-vp (actor s fallback) w (supply e target)))
    in add-modifiers x (object-assessment v (referent x) (referent target) p)
  read-vp x (event-object r y a v) z = event-meaning a x (read-vp (denote y) v z)
  read-vp x (passive-event r _ y a v) z = event-meaning a (agent-of y) (read-vp x v z)
  read-vp x (result-object r _ y v a) _ =
    event-meaning {r} whole x (binary v (agent-of a) (denote y))
  read-vp x (object-nominal v y z) _ =
    let target = denote y
    in add-modifiers x (add-modifiers target (object-description v (referent x) (referent target)
      (describe (referent target) z)))
  read-vp x (passive v) _ = binary v (ordinary personE) x
  read-vp x (passive-by v y) _ = binary v (denote y) x
  read-vp x (passive-prep v _ a) _ = prepositional v (agent-of a) x
  read-vp x (with-prep v y) _ = prepositional v x (denote y)
  read-vp x (admitted-to y) _ = admitted x (denote y)
  read-vp x (object-gap v) y = binary v x y
  read-vp x (prep-gap v) y = prepositional v x y
  read-vp x admitted-to-gap y = admitted x y
  read-vp x (tell-that r _ y i v) z =
    add-modifiers x (add-modifiers (denote r)
      (informed (referent x) (referent (denote r)) i (read-vp (denote y) v z)))
  read-vp x (declarative-clause c _ y i v) z =
    add-modifiers x (reported c (referent x) i (read-vp (denote y) v z))
  read-vp x (polar-clause c _ y i v) _ =
    add-modifiers x (inquiry c (referent x) i (read-vp (denote y) v tt))
  read-vp x (wh-complement c i b) _ =
    add-modifiers x (inquiry c (referent x) i (wh-content b))
  read-vp x (adverb-clause c i b) _ =
    add-modifiers x (inquiry c (referent x) i (adverb-content b))
  read-vp x (how-clause c p _ b) _ =
    add-modifiers x (inquiry c (referent x) (degree-inflection b) (degree-inquiry p (degree-content p b)))
  read-vp x (controlled-ing c a v) z = activity-in c (referent x) a (read-vp x v z)
  read-vp x (independent-ing c _ s a v) _ =
    add-modifiers x (activity-in c (referent x) a (read-vp (ordinary (ing-actor s)) v tt))
  read-vp x (raise-s-to r a v) z = sr r (marked-meaning a (read-vp x v z))
  read-vp x (bare-dare a v) z = sc dareV (referent x) (infinitive-meaning a (read-vp x v z))
  read-vp x (control-s-to c a v) z = sc c (referent x) (marked-meaning a (read-vp x v z))
  read-vp x (raise-o-to r y a v) z =
    add-modifiers x (orise r (referent x) (marked-meaning a (read-vp (denote y) v z)))
  read-vp x (ecm-passive-to r y a v) z =
    let source = agent-of y
    in add-modifiers source (orise r (referent source) (marked-meaning a (read-vp x v z)))
  read-vp x (control-o-to c y a v) z =
    add-modifiers x (oc c (referent x) (referent (denote y)) (marked-meaning a (read-vp (denote y) v z)))
  read-vp x (manner v a) z = manner-of a (read-vp x v z)
  read-vp x (degree-manner v a (adverb-standard c (clause-standard y t))) z =
    compared-events c a t (read-vp x v z) (read-vp (denote y) v z)
  read-vp x (degree-manner v a d) z = manner-degree a (manner-value d) (read-vp x v z)
  read-vp x (with-instrument v y) z =
    add-modifiers (denote y) (instrument (referent (denote y)) (read-vp x v z))
  read-vp x (first-place v) z = first-in-order (read-vp x v z)
  read-vp x (in-class v) z = classroom (read-vp x v z)
  read-vp x (tough-to a e s b v) _ =
    difficulty a (marked-meaning b (read-vp (actor s personE) v (supply e x)))
  read-vp x (degree-adjective d a) _ = add-modifiers x (measured d a (referent x))
  read-vp x (degree-to d a m) _ = measured-for d a (referent x) (modifier-meaning x m personE)

  entity : NP referential → Entity
  entity x = referent (denote x)

  vp-meaning : ∀ {k} → NP k → VP k closed → Proposition
  vp-meaning x v = read-vp (denote x) v tt

  -- Compare with the original interpretation via prior saturation.
  -- A purpose clause receives the same referent without replaying
  -- the matrix NP's modifiers, so prove this for any subject meaning.
  fill-delayed-value : ∀ {g} y (e : NonSubject g) x (c : Extraposition g) →
    delayed-meaning y c (supply e (denote x)) ≡ delayed-meaning y (fill-delayed e x c) tt
  fill-value : ∀ {k g} (s : NPMeaning k) (e : NonSubject g) x (v : VP k g) →
    read-vp s v (supply e (denote x)) ≡ read-vp s (fill-gap e x v) tt
  fill-delayed-value y e x (delayed-infinitive c s a v) rewrite fill-value (actor s y) e x v = refl
  fill-delayed-value y e x (delayed-that c m n i v) rewrite fill-value (denote n) e x v = refl

  fill-value placeholder e x (extrapose-s c) rewrite fill-delayed-value personE e x c = refl
  fill-value s e x (extrapose-o r y c)
    rewrite fill-delayed-value (implicit-actor (extraposer-verb r) (referent s) personE) e x c = refl
  fill-value s e x (depictive v d) rewrite fill-value s e x v = refl
  fill-value s e x (situated v p) rewrite fill-value s e x v = refl
  fill-value s e x (timed v w) rewrite fill-value s e x v = refl
  fill-value s e x (recurring v u) rewrite fill-value s e x v = refl
  fill-value s e x (lasting v p m) rewrite fill-value s e x v = refl
  fill-value s e x (tell-that r m y i v) rewrite fill-value (denote y) e x v = refl
  fill-value s e x (purpose-of m a v) rewrite fill-value (ordinary (referent s)) e x v = refl
  fill-value s direct x (object-gap v) = refl
  fill-value s direct x possess-gap = refl
  fill-value s prep x (prep-gap v) = refl
  fill-value s prep x admitted-to-gap = refl
  fill-value s e x (declarative-clause c m y i v) rewrite fill-value (denote y) e x v = refl
  fill-value s e x (controlled-ing c a v) rewrite fill-value s e x v = refl
  fill-value s e x (raise-s-to r a v) rewrite fill-value s e x v = refl
  fill-value s e x (bare-dare a v) rewrite fill-value s e x v = refl
  fill-value s e x (control-s-to c a v) rewrite fill-value s e x v = refl
  fill-value s e x (raise-o-to r y a v) rewrite fill-value (denote y) e x v = refl
  fill-value s e x (ecm-passive-to r y a v) rewrite fill-value s e x v = refl
  fill-value s e x (event-object r y a v) rewrite fill-value (denote y) e x v = refl
  fill-value s e x (passive-event r ok y a v) rewrite fill-value s e x v = refl
  fill-value s e x (control-o-to c y a v) rewrite fill-value (denote y) e x v = refl
  fill-value s e x (manner v a) rewrite fill-value s e x v = refl
  fill-value s e x (degree-manner v a (adverb-standard c (clause-standard y t)))
    rewrite fill-value s e x v | fill-value (denote y) e x v = refl
  fill-value s e x (degree-manner v a (adverb-standard c (nominal-standard y)))
    rewrite fill-value s e x v = refl
  fill-value s e x (degree-manner v a adverb-comparative) rewrite fill-value s e x v = refl
  fill-value s e x (degree-manner v a adverb-superlative) rewrite fill-value s e x v = refl
  fill-value s e x (with-instrument v y) rewrite fill-value s e x v = refl
  fill-value s e x (first-place v) rewrite fill-value s e x v = refl
  fill-value s e x (in-class v) rewrite fill-value s e x v = refl

  fill-meaning : ∀ {k g} (s : NP k) (e : NonSubject g) x (v : VP k g) →
    read-vp (denote s) v (supply e (denote x)) ≡ vp-meaning s (fill-gap e x v)
  fill-meaning s = fill-value (denote s)

  generic-reading : ∀ {g} → NonSubject g → NP referential →
                    VP referential g → Proposition
  generic-reading e x v = vp-meaning (ref personE) (fill-gap e x v)

  degree-reading : ∀ {g} → NP referential → VP referential g → Proposition
  degree-reading {closed} x v = vp-meaning x v
  degree-reading {direct-object} x v = generic-reading direct x v
  degree-reading {prep-object} x v = generic-reading prep x v

  scale-meaning : ScaleClause → Proposition
  scale-meaning (amount-change d x t v) = varying d (read-vp (denote x) v (ordinary thingE))
  scale-meaning (extent-change d x t v) = varying d (vp-meaning x v)
  scale-meaning (property-change a x t) = add-modifiers (denote x) (grade-of higher a (entity x))
  scale-meaning (manner-change a x t v) = manner-degree a adverb-comparative (vp-meaning x v)

  main-content : Maybe Frequency → Proposition → Proposition
  main-content nothing p = p
  main-content (just a) p = frequency-of a p

  -- The dependency in an adjunct is interpreted locally. It supplies
  -- no participant to the matrix, even when the marker is nominal.
  ever-content : EverMarker → EverClause → Proposition → Proposition
  ever-content m e@(nominal-ever w i d) =
    across-alternatives (participant-range w) (ever-readings m e) i (body (ordinary (representative w)) d)
  ever-content m e@(adverbial-ever c x i v) =
    across-alternatives (circumstance-range c) (ever-readings m e) i (vp-meaning x v)
  ever-content m e@(degree-ever p _ b) =
    across-alternatives (degree-range p) (ever-readings m e) (degree-inflection b) (degree-content p b)

-- The speech act is still a directive when its content is negative.
command-content : Context → Command → Proposition
command-content ρ (command _ positive n v) = Evaluation.vp-meaning ρ (pro (addressee n)) v
command-content ρ (command _ negative n v) = negated-event (Evaluation.vp-meaning ρ (pro (addressee n)) v)

-- The addressee of an unaddressed quotation must be supplied by
-- context. I never denotes the outer narrator merely by default.
quote-context : Context → Entity → Maybe Entity → Context
quote-context ρ s _ iP = s
quote-context ρ s (just y) youSgP = y
quote-context ρ s (just y) youPlP = y
quote-context ρ _ _ p = ρ p

module _ (ρ : Context) where
  open Evaluation ρ

  -- Pronouns in the host and the purpose clause may be resolved
  -- independently. The host's subject is still the actor of the purpose.
  purpose-in : Context → NP referential → PurposeHead → PurposeMarker closed →
               Aspect → VP referential closed → Proposition
  purpose-in σ x h m a v = add-modifiers (denote x)
    (with-purpose (host-event h (entity x))
      (marked-meaning (to-form (purpose-to m) a) (Evaluation.read-vp σ (ordinary (entity x)) v tt)))

  same-context : ∀ x h m a v → purpose-in ρ x h m a v ≡ vp-meaning x (purpose-vp h m a v)
  same-context x h m a v = refl

  report-content : Reporter → Entity → Maybe Entity → Quotation → Proposition
  report-content r s y (quote-statement x i v) =
    quotation-of r s y (assertion i) (Evaluation.vp-meaning (quote-context ρ s y) x v)
  report-content r s y (quote-polar x i v) =
    quotation-of r s y (polar-question i) (Evaluation.vp-meaning (quote-context ρ s y) x v)
  report-content r s y (quote-adverb i b) =
    quotation-of r s y (wh-question i) (Evaluation.adverb-content (quote-context ρ s y) b)
  report-content r s y (quote-query i b) =
    quotation-of r s y (wh-question i) (Evaluation.wh-content (quote-context ρ s y) b)
  report-content r s y (quote-directive c@(command p _ _ _) _) =
    quotation-of r s y (directive p) (command-content (quote-context ρ s y) c)

  meaning : Sentence → Proposition
  meaning (imperative c) = command-content ρ c
  meaning (direct-speech x r q _) with listener r
  ... | nothing = add-modifiers (denote x) (report-content r (entity x) nothing q)
  ... | just y = add-modifiers (denote x) (add-modifiers (denote y) (report-content r (entity x) (just (entity y)) q))
  meaning (clause-relative x v i w) = event-comment (vp-meaning x v) i (read-vp (ordinary eventE) w tt)
  meaning (with-ever x v a m e) = ever-content m e (main-content a (vp-meaning x v))
  meaning (exclamation p b) = high-degree p (degree-content p b)
  meaning (short-exclamation p _) = exclamative-phrase p
  meaning (adverbial-question b) = adverb-content b
  meaning (how-question p _ b) = degree-inquiry p (degree-content p b)
  meaning (correlative p q) = correlated (scale-tense p) (scale-meaning p) (scale-tense q) (scale-meaning q)
  meaning (simple x v) = vp-meaning x v
  meaning (supplemented x v (shared-part p part)) =
    circumstance p (participle-meaning (entity x) part) (vp-meaning x v)
  meaning (supplemented x v (absolute-part y p part)) =
    circumstance p (participle-value (denote y) part) (vp-meaning x v)
  meaning (wh-query b) = wh-content b
  meaning (frequent a x v) = frequency-of a (vp-meaning x v)
  meaning (cleft x i d) = focused (entity x) i (body (denote x) d)
  meaning (linked x v c y i w) = connection c (vp-meaning x v) i (vp-meaning y w)

  -- Evaluate an already parsed purpose construction with two contexts.
  meaning-with-purpose : Context → Sentence → Proposition
  meaning-with-purpose σ (simple x (purpose-vp h m a v)) = purpose-in σ x h m a v
  meaning-with-purpose σ s = meaning s

  interpret : (s : Sentence) → ClauseForm s → ClauseMeaning
  interpret (imperative c@(command p _ _ _)) (issue _) = message (imperative-force p) (command-content ρ c)
  interpret s@(direct-speech _ _ _ _) (quoted _ t _) = clause-meaning declarative (simple-positive t) (meaning s)
  interpret s@(clause-relative _ _ _ _) (commenting i) = clause-meaning declarative i (meaning s)
  interpret s@(with-ever _ _ _ _ _) (ever-order _ i _) = clause-meaning declarative i (meaning s)
  interpret s@(exclamation _ b) (exclaim _) = message (exclamative (just (degree-inflection b))) (meaning s)
  interpret s@(short-exclamation _ _) exclaim-alone = message (exclamative nothing) (meaning s)
  interpret s@(adverbial-question _) (ask-adverb i) = clause-meaning interrogative i (meaning s)
  interpret s@(how-question _ _ b) ask-how = clause-meaning interrogative (degree-inflection b) (meaning s)
  interpret s@(correlative p q) paired = clause-meaning declarative (simple-positive (scale-tense q)) (meaning s)
  interpret (simple x v) (utter m (clause i)) = clause-meaning m i (vp-meaning x v)
  interpret s (emphatic t _) = clause-meaning declarative (simple-positive t) (meaning s)
  interpret s (frequency-form _ i _) = clause-meaning declarative i (meaning s)
  interpret s (it-cleft t p _ _) = clause-meaning declarative (cleft-inflection t p) (meaning s)
  interpret (wh-query b) (ask i) = clause-meaning interrogative i (wh-content b)
  interpret s (initial-purpose i) = clause-meaning declarative i (meaning s)
  interpret s (with-participle _ i) = clause-meaning declarative i (meaning s)
  interpret s (connect i) = clause-meaning declarative i (meaning s)
  interpret s (fronted i) = clause-meaning declarative i (meaning s)
  interpret s (were-if _ i _ _) = clause-meaning declarative i (meaning s)
  interpret s (share-subject t) = clause-meaning declarative (infl t positive no-modal simple-aspect) (meaning s)
  interpret s (elide-vp t m a) = clause-meaning declarative (infl t positive m a) (meaning s)

  Literal : Sentence → Set
  Literal s = Appropriate (meaning s)

open Evaluation public
