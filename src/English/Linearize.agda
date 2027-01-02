{-# OPTIONS --safe #-}
module English.Linearize where

open import Agda.Builtin.Char using (Char; primToUpper)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
  renaming (primStringAppend to infixr 5 _++_)
open import English.Clause public
open import English.Morphology
open import English.Syntax

capitalize : String → String
capitalize word with primStringToList word
... | [] = word
... | c ∷ cs = primStringFromList (primToUpper c ∷ cs)

-- The parser uses the same split around the subject as the generator.
record Layout : Set where
  constructor layout
  field
    before after : List String
    selected : VerbForm

record Group : Set where
  constructor group
  field
    auxiliaries : List String
    selected : VerbForm

private
  spell : ∀ {f} → Tense → Agreement → Chain f → Group
  spell t a (main f) = group [] f
  spell t a (linking-be f) = group (be-form t a f ∷ []) f
  -- The marker stays with the infinitive across negation and inversion.
  spell t a (modal oughtM ▹ rest) with spell t a rest
  ... | group words f = group (modal-form t oughtM ∷ "to" ∷ words) f
  spell t a (aux ▹ rest) with spell t a rest
  ... | group words f = group (aux-form t a aux ∷ words) f

  negate : Polarity → List String → List String
  negate positive xs = xs
  negate negative xs = "not" ∷ xs

  position : Mood → Polarity → Group → Layout
  position _ _ (group [] f) = layout [] [] f
  position declarative negative (group ("can" ∷ vs) f) = layout [] ("cannot" ∷ vs) f
  position declarative p (group (v ∷ vs) f) = layout [] (v ∷ negate p vs) f
  position interrogative p (group (v ∷ vs) f) = layout (v ∷ []) (negate p vs) f

body-layout : Mood → Inflection → Head → Agreement → Layout
body-layout m i h a = position m (Inflection.polarity i)
  (spell (Inflection.tense i) a (chain m i h))

-- An initial negative adverb occupies the first position. Only
-- the order of the auxiliaries is shared with a direct question.
frequency-layout : FrequencyPosition → Frequency → Inflection → Head → Agreement → Layout
frequency-layout initial-position _ i h b = body-layout interrogative i h b
frequency-layout mid-position a i h b with body-layout declarative i h b
... | layout pre [] f = layout pre (frequency-words a []) f
... | layout pre (w ∷ ws) f = layout pre (w ∷ frequency-words a ws) f

emphatic-layout : Tense → Agreement → Layout
emphatic-layout t a = position declarative positive (spell t a (support ▹ main bare))

cleft-be : Tense → Polarity → Layout
cleft-be t p = body-layout declarative (cleft-inflection t p) linking (verb-agr (pronoun-concord itP))

-- Change just the finite word. In particular the local subject still
-- supplies the features of any reflexive in its own VP.
were-layout : Inflection → Head → Agreement → Layout
were-layout i h a with body-layout declarative i h a
... | layout [] ("was" ∷ ws) f = layout [] ("were" ∷ ws) f
... | order = order

-- Only a polar question starts with the fronted verb. A wh phrase
-- already occupies the start of an object question.
verb-layout : Mood → Inflection → Head → Agreement → Layout
verb-layout m i h a with body-layout m i h a
... | layout (v ∷ vs) after f = layout (capitalize v ∷ vs) after f
... | layout [] after f = layout [] after f

-- There is no finite verb in either chain. Tense and agreement are
-- immaterial to spell and to the final lexical verb.
data Nonfinite : Set where
  infinitive : Aspect → Nonfinite
  ing-form : IngAspect → Nonfinite

pattern gerundive a = ing-form a

to-words : ToMarker → List String
to-words plain-to = "to" ∷ []
to-words not-to = "not" ∷ "to" ∷ []
to-words to-not = "to" ∷ "not" ∷ []

purpose-words : ∀ {g} → PurposeMarker g → List String
purpose-words short-purpose = to-words plain-to
purpose-words m@(extended-purpose p _) = purpose-intro p ∷ to-words (purpose-to m)

event-complement : ∀ {r} → EventForm r → Nonfinite
event-complement whole = infinitive simple-aspect
event-complement (ongoing _) = ing-form simple-ing

passive-prefix : ∀ {r} → EventForm r → List String
passive-prefix whole = "to" ∷ []
passive-prefix (ongoing _) = []

predicator-prefix : ObjectPredicator adjective-C → List String
predicator-prefix seeAsV = "as" ∷ []
predicator-prefix _ = []

nonfinite-group : Nonfinite → Head → Group
nonfinite-group (infinitive a) h = spell present (agr third singular) (aspect-chain h a bare)
nonfinite-group (ing-form a) h = spell present (agr third singular) (aspect-chain h (ing-aspect a) ing)

punctuation : Mood → String
punctuation declarative = "."
punctuation interrogative = "?"

private
  prefix : List String → String → String
  prefix [] s = s
  prefix (w ∷ ws) s = w ++ " " ++ prefix ws s

  finite-text : String → Layout → (VerbForm → String) → String
  finite-text subject (layout before after f) render =
    prefix before (subject ++ " " ++ prefix after (render f))

-- The standard has its own agreement and tense. Its predicate is
-- supplied by the comparison. Only be or do is pronounced.
standard-aux : Head → Tense → Agreement → String
standard-aux linking t a = be-form t a finite
standard-aux passive-head t a = be-form t a finite
standard-aux lexical t a = aux-form t a support

-- The missing predicative complement leaves just the finite be chain.
copula-words : Inflection → Agreement → List String
copula-words i a = Layout.after (body-layout declarative i linking a)

private
  phrase : List String → String
  phrase [] = ""
  phrase (w ∷ []) = w
  phrase (w ∷ ws) = w ++ " " ++ phrase ws

  attach-relative : RelativeUse → String → String → String
  attach-relative restrictive a r = a ++ " " ++ r
  attach-relative supplementary a r = a ++ ", " ++ r ++ ","

np-text : ∀ {k} → Case → NP k → String

private
  wh-text : Mood → Inflection → WhBody → String
  adverb-text : Mood → Inflection → AdverbBody → String
  dependency-text : Mood → Concord → Inflection → Dependency → String
  degree-body-text : ∀ {p} → Mood → DegreeBody p → String
  degree-copula : Mood → NP referential → Tense → String
  degree-copula declarative x t = np-text nominative x ++ " " ++ be-form t (agreement x) finite
  degree-copula interrogative x t = be-form t (agreement x) finite ++ " " ++ np-text nominative x

  relative-text : ∀ {u h} → Concord → Inflection → RelativeClause u h → String
  predicate : ∀ {k g} → Tense → Concord → VP k g → VerbForm → String

  standard-text : Head → Standard (NP referential) → String
  standard-text _ (nominal-standard y) = np-text accusative y
  standard-text h (clause-standard y t) = np-text nominative y ++ " " ++ standard-aux h t (agreement y)

  manner-text : Head → Adverb → AdverbDegree (NP referential) → String
  manner-text _ a adverb-comparative = adverb-higher a
  manner-text _ a adverb-superlative = adverb-highest a
  manner-text h a (adverb-standard c y) =
    adverb-start c a ++ " " ++ comparison-marker c ++ " " ++ standard-text h y

  -- An uninverted predicate may follow an overt, extracted or shared subject.
  vp-text : ∀ {k g} → Concord → Inflection → VP k g → String
  vp-text a i v with body-layout declarative i (head v) (verb-agr a)
  ... | layout _ after f = prefix after (predicate (Inflection.tense i) a v f)

  clause-text : ∀ {k g} → NP k → Inflection → VP k g → String
  clause-text x i v = np-text nominative x ++ " " ++ vp-text (subject-concord x) i v

  were-text : ∀ {k} → NP k → Inflection → VP k closed → String
  were-text y j w = finite-text (np-text nominative y) (were-layout j (head w) (agreement y))
    (predicate (Inflection.tense j) (subject-concord y) w)

  ordered-clause : ∀ {k g} → Mood → NP k → Inflection → VP k g → String
  ordered-clause m x i v =
    finite-text (np-text nominative x) (body-layout m i (head v) (agreement x))
      (predicate (Inflection.tense i) (subject-concord x) v)

  -- Only a direct non-subject question calls for inversion and possible do.
  -- Relatives and embedded questions both use declarative order.
  dependency-text m a i (subject-site v) = vp-text a i v
  dependency-text m _ i (object-site e x v) = ordered-clause m x i v

  fronted-body : Mood → Inflection → PrepVerb → NP referential → String
  fronted-body m i v y = finite-text (np-text nominative y) (body-layout m i lexical (agreement y))
    (λ f → prep-stem (Inflection.tense i) (agreement y) f v)

  nominal-site-text : Mood → Inflection → WhNominal → Dependency → String
  nominal-site-text m i w d = wh-nominal-form w ++ " " ++ dependency-text m (wh-nominal-concord w) i d

  wh-text m i (wh-site w d) = nominal-site-text m i w d
  wh-text m i (whom-site e x v) = "whom " ++ ordered-clause m x i v
  wh-text m i (pp-site v p w x) = fronted-question-form v p w ++ " " ++ fronted-body m i v x

  adverb-text m i (adverb-site q x v _) = question-adverb q ++ " " ++ ordered-clause m x i v
  adverb-text m i (be-site q _ x) with body-layout m i linking (agreement x)
  ... | layout front after _ = question-adverb q ++ " " ++
    prefix front (phrase (np-text nominative x ∷ after))

  degree-body-text m (nominal-predicate _ x t) = degree-copula m x t
  degree-body-text m (adjectival-predicate x t) = degree-copula m x t
  degree-body-text m (fronted-object _ x i v) = ordered-clause m x i v
  degree-body-text m (fronted-manner x i v) = ordered-clause m x i v

  relative-text a i (marked r d) = relative-form r ++ " " ++ dependency-text declarative a i d
  relative-text a i (contact e y v) = dependency-text declarative a i (object-site e y v)
  relative-text a i (predicative m y) =
    prefix (declarative-prefix m) (np-text nominative y ++ " " ++ phrase (copula-words i (agreement y)))
  relative-text a i (nonrestrictive h d) =
    supplement-marker h ++ " " ++ dependency-text declarative a i d
  relative-text a i (objective-whom e y v) =
    "whom " ++ dependency-text declarative a i (object-site e y v)
  relative-text a i (fronted-pp h v p y) =
    fronted-form h v p ++ " " ++ fronted-body declarative i v y
  relative-text a i (whose-relative n m x d) = nominal-site-text declarative i (whose n m x) d
  relative-text a i (adverb-relative r y v) = relative-adverb r ++ " " ++ clause-text y i v

  nonfinite-text : ∀ {k g} → Concord → Nonfinite → VP k g → String
  nonfinite-text a form v with nonfinite-group form (head v)
  ... | group words f = prefix words (predicate present a v f)

  marked-text : ∀ {k g} → Concord → ToForm → VP k g → String
  marked-text b (to-form m a) v = prefix (to-words m) (nonfinite-text b (infinitive a) v)

  bound-to-text : ∀ {k g} → Concord → InfinitiveSubject k → ToForm → VP k g → String
  bound-to-text b implicit-subject a v = marked-text b a v
  bound-to-text _ (for-subject x) a v =
    "for " ++ np-text accusative x ++ " " ++ marked-text (subject-concord x) a v

  to-text : ∀ {k g} → InfinitiveSubject k → ToForm → VP k g → String
  to-text = bound-to-text generic

  delayed-text : ∀ {g} → Concord → Extraposition g → String
  delayed-text b (delayed-infinitive c s a v) =
    clause-adjective-form c ++ " " ++ bound-to-text b s a v
  delayed-text _ (delayed-that c m y i v) =
    finite-adjective-form c ++ " " ++ prefix (declarative-prefix m) (clause-text y i v)

  modifier-text : Concord → ToModifier → String
  modifier-text b (subject-modifier a v) = marked-text b a v
  modifier-text _ (object-modifier _ s a v) = to-text s a v

  participle-text : ∀ {k} → Concord → Participle k → String
  participle-text b (ing-part a v) = nonfinite-text b (ing-form a) v
  participle-text b (past-part v _) = predicate present b v participle

  ing-actor-text : IngActor → String
  ing-actor-text (genitive p) = possessive-form p
  ing-actor-text (objective p) = np-head accusative (personal-np p)

  ing-text : ∀ {g} → Concord → IngForm → VP referential g → String
  ing-text b (ing-infl p a) v = prefix (negate p []) (nonfinite-text b (ing-form a) v)

  gerund-text : Concord → Gerund → String
  gerund-text b (implicit-ing a v) = ing-text b a v
  gerund-text _ (overt-ing-clause s a v) =
    ing-actor-text s ++ " " ++ ing-text (ing-concord s) a v

  agent-text : PassiveAgent → String
  agent-text implicit-agent = ""
  agent-text (by-agent y) = " by " ++ np-text accusative y

  predication : ∀ {k} → Tense → Agreement → VerbForm → ObjectPredicator adjective-C →
                NP k → String → String
  predication t a f v y c = predicator-form t a f v ++ " " ++ np-text accusative y ++ " " ++
    prefix (predicator-prefix v) c

  predicate t a (unary v) f = unary-form t (verb-agr a) f v
  predicate t a (homeward m) f = unary-form t (verb-agr a) f (home-verb m) ++ " home"
  predicate t a (depictive v d) f = predicate t a v f ++ " " ++ secondary-form d
  predicate t a (purpose-vp h m b v) f =
    host-text h ++ " " ++ prefix (purpose-words m) (nonfinite-text a (infinitive b) v)
    where
    host-text : PurposeHead → String
    host-text (home-head u) = unary-form t (verb-agr a) f (home-verb u) ++ " home"
    host-text (sv-head u) = unary-form t (verb-agr a) f (purpose-unary u)
    host-text (svo-head u y) = binary-form t (verb-agr a) f (purpose-binary u) ++ " " ++ np-text accusative y
  predicate t a (located p) f = place-word p
  predicate t a (situated v p) f = predicate t a v f ++ " " ++ place-word p
  predicate t a (timed v w) f = predicate t a v f ++ " " ++ time-word w
  predicate t a (recurring v u) f = predicate t a v f ++ " " ++ interval-form u
  predicate t a (lasting v p m) f = predicate t a v f ++ " " ++ span-form p m
  predicate t a (over-distance u _ p m) f = unary-form t (verb-agr a) f u ++ " " ++ span-form p m
  predicate t a (measure-complement r m) f = measure-verb-form t (verb-agr a) f r ++ " " ++ measure-form m
  predicate t a (possess y) f = have-form t (verb-agr a) f ++ " " ++ np-text accusative y
  predicate t a possess-gap f = have-form t (verb-agr a) f
  predicate t a (link-adjective v _ c) f = link-form t (verb-agr a) f v ++ " " ++ adjective-form c
  predicate t a (link-nominal v _ y) f = link-form t (verb-agr a) f v ++ " " ++ np-text accusative y
  predicate t a (copular c) f = adjective-form c
  predicate t a (copular-np y) f = np-text accusative y
  predicate t a (copular-to (nominal-infinitive s b v)) f = to-text s b v
  predicate t a (clause-property c) f = clause-adjective-form c
  predicate t a (extrapose-s c) f = delayed-text generic c
  predicate t a (extrapose-o r y c) f =
    let v = extraposer-verb r
    in predication t (verb-agr a) f v y (delayed-text (implicit-actor v a generic) c)
  predicate t a (equate-clauses (nominal-infinitive s b v)) f = to-text s b v
  predicate t a (equate-ing c) f = gerund-text a c
  predicate t a (compare-to c adj y) f = comparison-form c adj ++ " " ++ np-text accusative y
  predicate t a (compare-clause c adj y u) f =
    comparison-form c adj ++ " " ++ standard-text linking (clause-standard y u)
  predicate t a (extent m s _) f = measure-form m ++ " " ++ adjective-form (scale-adjective s)
  predicate t a (difference m s nothing) f = difference-form m s
  predicate t a (difference m s (just y)) f = difference-form m s ++ " than " ++ standard-text linking y
  predicate t a (graded g adj) f = grade-form g adj
  predicate t a (compare-amount h q m n y) f =
    amount-verb t (verb-agr a) f h ++ " " ++ quantity-form q ++ " " ++ amount-body m n ++
    " " ++ quantity-marker q ++ " " ++ standard-text lexical y
  predicate t a rain f = rain-form t (verb-agr a) f
  predicate t a be-a-problem f = "a problem"
  predicate t a (transitive v y) f = with-object t (verb-agr a) f v (np-text accusative y)
  predicate t a (particle-first v y _) f = binary-form t (verb-agr a) f (phrasal v) ++ " " ++ np-text accusative y
  predicate t a (reflexive v) f = with-object t (verb-agr a) f v (self-form a)
  predicate t a (double-object v y z) f =
    transfer-form t (verb-agr a) f v ++ " " ++ np-text accusative y ++ " " ++ np-text accusative z
  predicate t a (to-dative v z y) f =
    transfer-form t (verb-agr a) f v ++ " " ++ np-text accusative z ++ " to " ++ np-text accusative y
  predicate t a (object-predicate v y c) f =
    predication t (verb-agr a) f v y (adjective-form c)
  predicate t a (object-tough-to v y c _ s b w) f =
    predication t (verb-agr a) f v y
      (tough-form c ++ " " ++ bound-to-text (implicit-actor v a generic) s b w)
  predicate t a (event-object r y b v) f =
    event-form t (verb-agr a) f r ++ " " ++ np-text accusative y ++ " " ++
    nonfinite-text (subject-concord y) (event-complement b) v
  predicate t a (passive-event r _ y b v) f =
    event-form t (verb-agr a) f r ++ agent-text y ++ " " ++
    prefix (passive-prefix b) (nonfinite-text a (event-complement b) v)
  predicate t a (result-object r _ y v z) f =
    event-form t (verb-agr a) f r ++ " " ++ np-text accusative y ++ " " ++
    binary-form present (agreement y) participle v ++ agent-text z
  predicate t a (object-nominal v y z) f =
    predicator-form t (verb-agr a) f v ++ " " ++ np-text accusative y ++ " " ++ np-text accusative z
  predicate t a (object-gap v) f = binary-form t (verb-agr a) f v
  predicate t a (passive v) f = binary-form t (verb-agr a) f v
  predicate t a (passive-by v y) f = binary-form t (verb-agr a) f v ++ " by " ++ np-text accusative y
  predicate t a (with-prep v y) f = prep-form t (verb-agr a) f v ++ " " ++ np-text accusative y
  predicate t a (prep-gap v) f = prep-form t (verb-agr a) f v
  predicate t a (passive-prep v _ z) f = prep-form t (verb-agr a) f v ++ agent-text z
  predicate t a (admitted-to y) f = "admitted to " ++ np-text accusative y
  predicate t a admitted-to-gap f = "admitted to"
  predicate t a (tell-that r m y i v) f =
    object-controller-form t (verb-agr a) f tellV ++ " " ++ np-text accusative r ++ " " ++
    prefix (declarative-prefix m) (clause-text y i v)
  predicate t a (declarative-clause c m y i v) f =
    complement-form t (verb-agr a) f c ++ " " ++ prefix (declarative-prefix m) (clause-text y i v)
  predicate t a (polar-clause c m y i v) f =
    complement-form t (verb-agr a) f c ++ " " ++ marker-form m ++ " " ++ clause-text y i v
  predicate t a (wh-complement c i b) f =
    complement-form t (verb-agr a) f c ++ " " ++ wh-text declarative i b
  predicate t a (adverb-clause c i b) f =
    complement-form t (verb-agr a) f c ++ " " ++ adverb-text declarative i b
  predicate t a (how-clause c p _ b) f =
    complement-form t (verb-agr a) f c ++ " " ++ front-degree-form p ++ " " ++ degree-body-text declarative b
  predicate t a (controlled-ing c b v) f =
    complement-form t (verb-agr a) f c ++ " " ++ ing-text a b v
  predicate t a (independent-ing c _ s b v) f =
    complement-form t (verb-agr a) f c ++ " " ++ gerund-text a (overt-ing-clause s b v)
  predicate t a (raise-s-to r b v) f =
    raiser-form t (verb-agr a) f r ++ " " ++ marked-text a b v
  predicate t a (bare-dare b v) f =
    complement-form t (verb-agr a) f dareV ++ " " ++ nonfinite-text a (infinitive b) v
  predicate t a (control-s-to c b v) f =
    complement-form t (verb-agr a) f c ++ " " ++ marked-text a b v
  predicate t a (raise-o-to r y b v) f =
    object-raiser-form t (verb-agr a) f r ++ " " ++ np-text accusative y ++ " " ++
    marked-text (subject-concord y) b v
  predicate t a (ecm-passive-to r y b v) f =
    object-raiser-form t (verb-agr a) f r ++ agent-text y ++ " " ++ marked-text a b v
  predicate t a (control-o-to c y b v) f =
    object-controller-form t (verb-agr a) f c ++ " " ++ np-text accusative y ++ " " ++
    marked-text (subject-concord y) b v
  predicate t a (tough-to c _ s b v) f = tough-form c ++ " " ++ to-text s b v
  predicate t a (degree-adjective d c) f = degree-form d c
  predicate t a (degree-to d c m) f = degree-form d c ++ " " ++ modifier-text a m
  predicate t a (manner v adv) f = predicate t a v f ++ " " ++ adverb-form adv
  predicate t a (degree-manner v adv d) f = predicate t a v f ++ " " ++ manner-text (head v) adv d
  predicate t a (with-instrument v y) f = predicate t a v f ++ " with " ++ np-text accusative y
  predicate t a (first-place v) f = predicate t a v f ++ " first"
  predicate t a (in-class v) f = predicate t a v f ++ " in this class"

np-text c (and-np x y) = np-text c x ++ " " ++ connector-form (coordinate andC) ++ " " ++ np-text c y
np-text c (apposed f _ a) = pair (apposition-order a) (fixed-form f) (np-head c (appositive-np a))
  where
  pair : Naming → String → String → String
  pair identifying name d = d ++ " " ++ name
  pair added-name name d = d ++ ", " ++ name ++ ","
  pair added-description name d = name ++ ", " ++ d ++ ","
np-text c x@(with-content _ _ _ (noun-clause m _ y i v)) =
  np-head c x ++ " " ++ prefix (declarative-prefix m) (clause-text y i v)
np-text c x@(article-noun (asArt _ y) _) = np-head c x ++ " as " ++ np-text accusative y
np-text c x@(article-noun (noLessArt y) _) = np-head c x ++ " than " ++ np-text accusative y
np-text c x@(with-noun _ _ _ y) = np-head c x ++ " with " ++ np-text accusative y
np-text c x@(free-relative w i d) =
  np-head c x ++ " " ++ dependency-text declarative (wh-concord w) i d
np-text c x@(of-noun _ _ _ y) = np-head c x ++ " of " ++ np-text accusative y
np-text c x@(relative-np u (of-head _ _ _ y) i r) =
  attach-relative u (np-head c x ++ " of " ++ np-text accusative y) (relative-text (subject-concord x) i r)
np-text c x@(relative-np u _ i r) = attach-relative u (np-head c x) (relative-text (subject-concord x) i r)
np-text c x@(to-modified _ _ _ m) =
  np-head c x ++ " " ++ modifier-text (subject-concord x) m
np-text c x@(post-modified _ _ _ p) =
  np-head c x ++ " " ++ participle-text (subject-concord x) p
np-text c (to-subject (nominal-infinitive s a v)) = to-text s a v
np-text c (ing-subject g) = gerund-text generic g
np-text c x = np-head c x

-- A supplement closes with a comma inside a larger phrase. A shared
-- comma or a sentence boundary already marks the end of the supplement.
private
  boundaries : List Char → List Char
  boundaries [] = []
  boundaries (',' ∷ []) = []
  boundaries (',' ∷ cs@(',' ∷ _)) = boundaries cs
  boundaries (',' ∷ cs@('.' ∷ _)) = boundaries cs
  boundaries (',' ∷ cs@('?' ∷ _)) = boundaries cs
  boundaries (',' ∷ cs@('!' ∷ _)) = boundaries cs
  boundaries (c ∷ cs) = c ∷ boundaries cs

  punctuate : String → String
  punctuate s = primStringFromList (boundaries (primStringToList s))

np-form : ∀ {k} → Case → NP k → String
-- The parser spells many simple candidates while matching a head.
-- They cannot contain a supplement, so avoid scanning their spelling.
np-form c x@(common _ _ _) = np-head c x
np-form c x@(pre-modified _ _ _) = np-head c x
np-form c x@(possessed _ _) = np-head c x
np-form c x@(pro _) = np-head c x
np-form c x@(fixed _) = np-head c x
np-form c x = punctuate (np-text c x)

private
  part-text : ∀ {k} → Concord → Polarity → Participle k → String
  part-text b positive p = participle-text b p
  part-text b negative p = "not " ++ participle-text b p

  supplement-text : ∀ {k} → NP k → ParticipialClause k → String
  supplement-text x (shared-part pol p) = part-text (subject-concord x) pol p
  supplement-text _ (absolute-part y pol p) =
    np-text nominative y ++ " " ++ part-text (subject-concord y) pol p

subject-form : ∀ {k} → Mood → NP k → String
subject-form declarative x = capitalize (np-text nominative x)
subject-form interrogative x = np-text nominative x

-- The surviving auxiliary is the one eligible for inversion, with the
-- agreement of the new subject. This also handles lexical do-support.
ellipsis-text : ∀ {k} → Agreement → Inflection → VP k closed → String
ellipsis-text a i v = prefix (Layout.before (body-layout interrogative i (head v) a)) "too"

private
  scale-text : ScaleClause → String
  scale-text (amount-change d x t v) = trend-form d ++ " " ++ clause-text x (simple-positive t) v
  scale-text (extent-change d x t v) = trend-form d ++ " " ++ clause-text x (simple-positive t) v
  scale-text (property-change a x t) = comparative-form a ++ " " ++ np-text nominative x ++
    " " ++ be-form t (agreement x) finite
  scale-text (manner-change a x t v) = adverb-higher a ++ " " ++ clause-text x (simple-positive t) v

  ever-text : EverMarker → EverClause → String
  ever-text m (nominal-ever w i d) =
    ever-form m w ++ " " ++ dependency-text declarative (wh-concord w) i d
  ever-text m (adverbial-ever c x i v) = circumstance-form m c ++ " " ++ clause-text x i v
  ever-text m (degree-ever p ok b) = ever-degree-form m p ok ++ " " ++ degree-body-text declarative b

  frequency-text : ∀ {k} → FrequencyPosition → Frequency → NP k → Inflection → VP k closed → String
  frequency-text pos a x i v =
    finite-text (np-text nominative x) (frequency-layout pos a i (head v) (agreement x))
      (predicate (Inflection.tense i) (subject-concord x) v)

  main-text : ∀ {k} → Maybe Frequency → NP k → Inflection → VP k closed → String
  main-text nothing = clause-text
  main-text (just a) = frequency-text mid-position a

  frequency-start : FrequencyPosition → Frequency → String → String
  frequency-start mid-position _ s = capitalize s
  frequency-start initial-position a s = capitalize (prefix (frequency-words a []) s)

exclamation-mark : ExclamationMark → String
exclamation-mark bang = "!"
exclamation-mark period = "."

opening : QuoteStyle → String
opening straight-quotes = "\""
opening curly-quotes = "“"

closing : QuoteStyle → String
closing straight-quotes = "\""
closing curly-quotes = "”"

report-verb : Tense → Agreement → Reporter → String
report-verb t a (report-say _) = complement-form t a finite sayV
report-verb t a (report-ask _) = complement-form t a finite askV
report-verb t a (report-tell _) = object-controller-form t a finite tellV

courtesy-words : Courtesy → List String
courtesy-words plain-command = []
courtesy-words please = "please" ∷ []

-- A negative imperative uses do even with be and with a passive.
command-aux : Polarity → List String
command-aux positive = []
command-aux negative = "do" ∷ "not" ∷ []

command-text : Command → ExclamationMark → String
command-text (command p q n v) mark =
  capitalize (prefix (courtesy-words p) (prefix (command-aux q)
    (nonfinite-text (pronoun-concord (addressee n)) (infinitive simple-aspect) v))) ++ exclamation-mark mark

private
  listener-text : Reporter → String
  listener-text (report-say (just y)) = " to " ++ np-text accusative y
  listener-text (report-ask (just y)) = " " ++ np-text accusative y
  listener-text (report-tell y) = " " ++ np-text accusative y
  listener-text _ = ""

  sentence-text : ∀ {k} → Mood → NP k → Inflection → VP k closed → String
  sentence-text m x i v =
    finite-text (subject-form m x) (verb-layout m i (head v) (agreement x))
      (predicate (Inflection.tense i) (subject-concord x) v) ++ punctuation m

  question-text : Inflection → WhBody → String
  question-text i b = capitalize (wh-text interrogative i b) ++ "?"

quote-text : Quotation → String
quote-text (quote-statement x i v) = sentence-text declarative x i v
quote-text (quote-polar x i v) = sentence-text interrogative x i v
quote-text (quote-adverb i b) = capitalize (adverb-text interrogative i b) ++ "?"
quote-text (quote-query i b) = question-text i b
quote-text (quote-directive c mark) = command-text c mark

raw-sentence : (s : Sentence) → ClauseForm s → String
raw-sentence (imperative c) (issue mark) = command-text c mark
raw-sentence (clause-relative x v j w) (commenting i) =
  capitalize (clause-text x i v) ++ ", which " ++ vp-text (pronoun-concord itP) j w ++ "."
raw-sentence (direct-speech x r q _) (quoted _ t style) =
  capitalize (np-text nominative x) ++ " " ++ report-verb t (agreement x) r ++ listener-text r ++
  ", " ++ opening style ++ quote-text q ++ closing style
raw-sentence (with-ever x v a m e) (ever-order initial-ever i _) =
  capitalize (ever-text m e) ++ ", " ++ main-text a x i v ++ "."
raw-sentence (with-ever x v a m e) (ever-order final-ever i _) =
  capitalize (main-text a x i v) ++ ", " ++ ever-text m e ++ "."
raw-sentence (with-ever x v a m e) (ever-order integrated-ever i _) =
  capitalize (main-text a x i v) ++ " " ++ ever-text m e ++ "."
raw-sentence (exclamation p b) (exclaim mark) =
  capitalize (front-degree-form p) ++ " " ++ degree-body-text declarative b ++ exclamation-mark mark
raw-sentence (short-exclamation p _) exclaim-alone = capitalize (front-degree-form p) ++ "!"
raw-sentence (adverbial-question b) (ask-adverb i) = capitalize (adverb-text interrogative i b) ++ "?"
raw-sentence (how-question p _ b) ask-how =
  capitalize (front-degree-form p) ++ " " ++ degree-body-text interrogative b ++ "?"
raw-sentence (correlative p q) paired = "The " ++ scale-text p ++ ", the " ++ scale-text q ++ "."
raw-sentence (simple x (purpose-vp h m a v)) (initial-purpose i) =
  capitalize (prefix (purpose-words m) (nonfinite-text (subject-concord x) (infinitive a) v)) ++
  ", " ++ clause-text x i (host-vp h) ++ "."
raw-sentence (simple x v) (emphatic t _) =
  finite-text (capitalize (np-text nominative x)) (emphatic-layout t (agreement x))
    (predicate t (subject-concord x) v) ++ "."
raw-sentence (frequent a x v) (frequency-form pos i _) =
  frequency-start pos a (frequency-text pos a x i v) ++ "."
raw-sentence (cleft x i d) (it-cleft t p c marker) =
  prefix ("It" ∷ Layout.after (cleft-be t p)) (np-text (focus-case c) x ++ " " ++
    prefix (cleft-prefix marker) (dependency-text declarative (cleft-concord (focus-case c) x) i d)) ++ "."
raw-sentence (simple x v) (utter m (clause i)) = sentence-text m x i v
raw-sentence (supplemented x v p) (with-participle before-main i) =
  capitalize (supplement-text x p) ++ ", " ++ clause-text x i v ++ "."
raw-sentence (supplemented x v p) (with-participle after-main i) =
  capitalize (clause-text x i v) ++ ", " ++ supplement-text x p ++ "."
raw-sentence (wh-query b) (ask i) = question-text i b
raw-sentence (linked x v c y j w) (connect i) =
  capitalize (clause-text x i v) ++ " " ++ connector-form c ++ " " ++ clause-text y j w ++ "."
raw-sentence (linked x v c y j w) (fronted i) =
  capitalize (connector-form c) ++ " " ++ clause-text y j w ++ ", " ++ clause-text x i v ++ "."
raw-sentence (linked x v c y j w) (were-if before-main i _ _) =
  capitalize (connector-form c) ++ " " ++ were-text y j w ++ ", " ++ clause-text x i v ++ "."
raw-sentence (linked x v c y j w) (were-if after-main i _ _) =
  capitalize (clause-text x i v) ++ " " ++ connector-form c ++ " " ++ were-text y j w ++ "."
raw-sentence (linked x v c _ i w) (share-subject _) =
  capitalize (clause-text x i v) ++ " " ++ connector-form c ++ " " ++ vp-text (subject-concord x) i w ++ "."
raw-sentence (linked x v c y i _) (elide-vp _ _ _) =
  capitalize (clause-text x i v) ++ " " ++ connector-form c ++ " " ++
  np-text nominative y ++ " " ++ ellipsis-text (agreement y) i v ++ "."

linearize : (s : Sentence) → ClauseForm s → String
linearize s f = punctuate (raw-sentence s f)
