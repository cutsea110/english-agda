{-# OPTIONS --safe #-}
module English.Clause where

open import English.Features public
open import English.Syntax public using (Head; lexical; linking; passive-head; ExclamationMark; bang; period)
open import English.Syntax
open import English.Morphology using (agreement)

data Mood : Set where
  declarative interrogative : Mood

-- All VP constructors now have a surface realization.
data Clause : Sentence → Set where
  clause : ∀ {k} {x : NP k} {v} → Inflection → Clause (simple x v)

data Placement : Set where
  before-main after-main : Placement

-- In an if-clause only the finite be can take irrealis were.
-- A perfect has finite had, even if a later auxiliary is been.
were-slot : Inflection → Head → Bool
were-slot (infl past _ no-modal simple-aspect) linking = true
were-slot (infl past _ no-modal simple-aspect) passive-head = true
were-slot (infl past _ no-modal progressive) _ = true
were-slot _ _ = false

-- Consequents in the remote conditional fragment.
remote-result : Inflection → Bool
remote-result (infl past _ (with-modal willM) _) = true
remote-result (infl past _ (with-modal canM) _) = true
remote-result (infl past _ (with-modal mayM) _) = true
remote-result (infl present _ (with-modal shouldM) _) = true
remote-result _ = false

data FrequencyPosition : Set where
  mid-position initial-position : FrequencyPosition

simple-positive : Tense → Inflection
simple-positive t = infl t positive no-modal simple-aspect

cleft-inflection : Tense → Polarity → Inflection
cleft-inflection t p = infl t p no-modal simple-aspect

degree-inflection : ∀ {p} → DegreeBody p → Inflection
degree-inflection (nominal-predicate _ _ t) = simple-positive t
degree-inflection (adjectival-predicate _ t) = simple-positive t
degree-inflection (fronted-object _ _ i _) = i
degree-inflection (fronted-manner _ i _) = i

data QuoteStyle : Set where
  straight-quotes curly-quotes : QuoteStyle

data MainLicense : Maybe Frequency → Inflection → Set where
  plain-main : ∀ {i} → MainLicense nothing i
  positive-main : ∀ {a i} → Inflection.polarity i ≡ positive → MainLicense (just a) i

-- Reserve unpunctuated postverbal nominal -ever clauses for objects.
data EverPosition : EverClause → Set where
  initial-ever final-ever : ∀ {e} → EverPosition e
  integrated-ever : ∀ {k c} {y : NP k} {j w} → EverPosition (adverbial-ever c y j w)

-- In a quotation with one explicit addressee, silent you has
-- that NP's number. Its grammatical person remains second.
quote-agreement : Reporter → Quotation → Bool
quote-agreement r (quote-directive (command _ _ n _) _) with listener r
... | nothing = true
... | just y = agrees (Agreement.number (agreement y)) n
  where
  agrees : Number → Number → Bool
  agrees singular singular = true
  agrees plural plural = true
  agrees _ _ = false
quote-agreement _ _ = true

data ClauseForm : Sentence → Set where
  issue : ∀ {c} → ExclamationMark → ClauseForm (imperative c)
  commenting : ∀ {k} {x : NP k} {v j w} → Inflection → ClauseForm (clause-relative x v j w)
  quoted : ∀ {x r q ok} → quote-agreement r q ≡ true → Tense → QuoteStyle →
           ClauseForm (direct-speech x r q ok)
  ever-order : ∀ {k} {x : NP k} {v a m e} → EverPosition e → (i : Inflection) →
               MainLicense a i → ClauseForm (with-ever x v a m e)
  exclaim : ∀ {p b} → ExclamationMark → ClauseForm (exclamation p b)
  exclaim-alone : ∀ {p ok} → ClauseForm (short-exclamation p ok)
  ask-adverb : ∀ {b} → Inflection → ClauseForm (adverbial-question b)
  ask-how : ∀ {p ok b} → ClauseForm (how-question p ok b)
  paired : ∀ {first-clause second-clause} → ClauseForm (correlative first-clause second-clause)
  -- Emphatic do carries the only tense of a positive simple lexical VP.
  emphatic : ∀ {k} {x : NP k} {v} → Tense → head v ≡ lexical → ClauseForm (simple x v)
  frequency-form : ∀ {k} {x : NP k} {v a} → FrequencyPosition → (i : Inflection) →
                   Inflection.polarity i ≡ positive → ClauseForm (frequent a x v)
  it-cleft : ∀ {x i d} → Tense → Polarity → FocusCase x d → CleftMarker x d → ClauseForm (cleft x i d)
  -- The very same subject controls an initial or final purpose clause.
  initial-purpose : ∀ {x h m a v} → Inflection → ClauseForm (simple x (purpose-vp h m a v))
  with-participle : ∀ {k} {x : NP k} {v p} → Placement → Inflection →
                    ClauseForm (supplemented x v p)
  utter : ∀ {s} → Mood → Clause s → ClauseForm s
  ask : ∀ {b} → Inflection → ClauseForm (wh-query b)
  connect : ∀ {k l} {x : NP k} {y : NP l} {v c j w} →
            Inflection → ClauseForm (linked x v c y j w)
  fronted : ∀ {k l} {x : NP k} {y : NP l} {v c j w} →
            Inflection → ClauseForm (linked x v (subordinate c) y j w)
  -- Mark only the special realization of be. The two closed VPs and
  -- their independent subjects are the same as in an ordinary link.
  were-if : ∀ {k l} {x : NP k} {y : NP l} {v j w} →
            Placement → (i : Inflection) → were-slot j (head w) ≡ true → remote-result i ≡ true →
            ClauseForm (linked x v (subordinate ifC) y j w)
  -- The omitted material is shared in the tree. No equality test on
  -- words or denotations can license a different second subject or VP.
  share-subject : ∀ {k} {x : NP k} {v c w} (t : Tense) →
    ClauseForm (linked x v (coordinate c) x (infl t positive no-modal simple-aspect) w)
  elide-vp : ∀ {k} {x y : NP k} {v} (t : Tense) (m : Modality t) (a : Aspect) →
    ClauseForm (linked x v (coordinate andC) y (infl t positive m a) v)

pattern statement c = utter declarative c
pattern question c = utter interrogative c
pattern affirmative t = statement (clause (infl t positive no-modal simple-aspect))
pattern quote-form t style = quoted refl t style
pattern present-affirmative = affirmative present
pattern past-affirmative = affirmative past

-- In ordinary clauses the semi-modals need and dare require negation
-- or inversion. Lexical need/dare have no such filter.
licensed : ∀ {t} → Mood → Polarity → Modality t → Bool
licensed declarative positive (with-modal needM) = false
licensed declarative positive (with-modal dareM) = false
licensed _ _ _ = true

-- A negative adverbial licenses need/dare in either order. We exclude
-- a second negative (not), independently of the adverb's position.
frequency-licensed : ∀ {t} → Polarity → Modality t → Bool
frequency-licensed positive _ = true
frequency-licensed negative _ = false

data Chain : VerbForm → Set where
  main : (f : VerbForm) → Chain f
  linking-be : (f : VerbForm) → Chain f
  _▹_ : ∀ {f g} → Auxiliary f g → Chain g → Chain f

infixr 5 _▹_

private
  core : Head → (f : VerbForm) → Chain f
  core lexical f = main f
  core linking f = linking-be f
  core passive-head f = passive-be ▹ main participle

aspect-chain : Head → Aspect → (f : VerbForm) → Chain f
aspect-chain h simple-aspect f = core h f
aspect-chain h progressive f = progressive-be ▹ core h ing
aspect-chain h perfect f = perfect-have ▹ core h participle
aspect-chain h perfect-progressive f = perfect-have ▹ progressive-be ▹ core h ing

-- The only finite lexical verb without an auxiliary is in a positive statement.
chain : Mood → Inflection → Head → Chain finite
chain declarative (infl _ positive no-modal simple-aspect) lexical = main finite
chain _ (infl _ _ no-modal simple-aspect) lexical = support ▹ main bare
chain _ (infl _ _ no-modal a) h = aspect-chain h a finite
chain _ (infl _ _ (with-modal m) a) h = modal m ▹ aspect-chain h a bare
