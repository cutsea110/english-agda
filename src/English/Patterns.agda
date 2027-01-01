{-# OPTIONS --safe #-}
module English.Patterns where

open import Agda.Builtin.List using (List; [])
open import English.Clause
open import English.Syntax
open import English.Speech public
open import English.Modals public
open import English.Conditionals public
open import English.Parse using (Analysis; written)

-- A teaching view of a clause after parsing. Source categories survive
-- in the tree, even when two clauses share the same five-pattern label.
data ObjectForm : Set where
  noun-O measure-O that-O question-O gerund-O infinitive-O : ObjectForm

data Pattern : Set where
  SV SVOO : Pattern
  SVC SVOC : ComplementCategory → Pattern
  SVO : ObjectForm → Pattern
  other : Pattern

-- Classify the valence of the local head. A wh object still occupies
-- the O position, and adjuncts do not change a clause's pattern.
pattern-of : ∀ {k g} → VP k g → Pattern
pattern-of (unary favoriteColorV) = SVC noun-C
pattern-of (unary _) = SV
pattern-of (homeward _) = SV
pattern-of (depictive v _) = pattern-of v
pattern-of (purpose-vp h _ _ _) = host-pattern h
  where
  host-pattern : PurposeHead → Pattern
  host-pattern (svo-head _ _) = SVO noun-O
  host-pattern _ = SV
pattern-of (tell-that _ _ _ _ _) = SVOO
pattern-of (situated v _) = pattern-of v
pattern-of (timed v _) = pattern-of v
pattern-of (recurring v _) = pattern-of v
pattern-of (lasting v _ _) = pattern-of v
pattern-of (over-distance _ _ _ _) = SV
pattern-of (measure-complement _ _) = SVO measure-O
pattern-of (with-prep _ _) = SV
pattern-of (prep-gap _) = SV
pattern-of rain = SV
pattern-of (link-adjective _ _ _) = SVC adjective-C
pattern-of (link-nominal _ _ _) = SVC noun-C
pattern-of (copular _) = SVC adjective-C
pattern-of (copular-np _) = SVC noun-C
pattern-of (clause-property _) = SVC adjective-C
pattern-of (extrapose-s _) = SVC adjective-C
pattern-of (extrapose-o _ _ _) = SVOC adjective-C
pattern-of (copular-to _) = SVC infinitive-C
pattern-of (equate-clauses _) = SVC infinitive-C
pattern-of (equate-ing _) = SVC gerund-C
pattern-of (possess _) = SVO noun-O
pattern-of possess-gap = SVO noun-O
pattern-of (compare-to _ _ _) = SVC adjective-C
pattern-of (compare-clause _ _ _ _) = SVC adjective-C
pattern-of (extent _ _ _) = SVC adjective-C
pattern-of (difference _ _ _) = SVC adjective-C
pattern-of (graded _ _) = SVC adjective-C
pattern-of (compare-amount _ _ _ _ _) = SVO noun-O
pattern-of (tough-to _ _ _ _ _) = SVC adjective-C
pattern-of (degree-adjective _ _) = SVC adjective-C
pattern-of (degree-to _ _ _) = SVC adjective-C
pattern-of (transitive _ _) = SVO noun-O
pattern-of (particle-first _ _ _) = SVO noun-O
pattern-of (object-gap _) = SVO noun-O
pattern-of (reflexive _) = SVO noun-O
pattern-of (declarative-clause _ _ _ _ _) = SVO that-O
pattern-of (polar-clause _ _ _ _ _) = SVO question-O
pattern-of (wh-complement _ _ _) = SVO question-O
pattern-of (adverb-clause _ _ _) = SVO question-O
pattern-of (how-clause _ _ _ _) = SVO question-O
pattern-of (controlled-ing _ _ _) = SVO gerund-O
pattern-of (independent-ing _ _ _ _ _) = SVO gerund-O
pattern-of (raise-s-to haveToV _ v) = pattern-of v
pattern-of (raise-s-to needToV _ v) = pattern-of v
pattern-of (control-s-to ableA _ v) = pattern-of v
pattern-of (control-s-to dareV _ v) = pattern-of v
pattern-of (bare-dare _ v) = pattern-of v
pattern-of (control-s-to wantV _ _) = SVO infinitive-O
pattern-of (control-s-to tryV _ _) = SVO infinitive-O
pattern-of (double-object _ _ _) = SVOO
pattern-of (to-dative _ _ _) = SVO noun-O
pattern-of (object-predicate _ _ _) = SVOC adjective-C
pattern-of (object-tough-to _ _ _ _ _ _ _) = SVOC adjective-C
pattern-of (event-object _ _ whole _) = SVOC bare-C
pattern-of (event-object _ _ (ongoing _) _) = SVOC participle-C
pattern-of (result-object _ _ _ _ _) = SVOC participle-C
pattern-of (raise-o-to _ _ _ _) = SVOC infinitive-C
pattern-of (object-nominal _ _ _) = SVOC noun-C
pattern-of (manner v _) = pattern-of v
pattern-of (degree-manner v _ _) = pattern-of v
pattern-of (with-instrument v _) = pattern-of v
pattern-of (first-place v) = pattern-of v
pattern-of (in-class v) = pattern-of v
pattern-of _ = other

degree-pattern : ∀ {p} → DegreeBody p → Pattern
degree-pattern (nominal-predicate _ _ _) = SVC noun-C
degree-pattern (adjectival-predicate _ _) = SVC adjective-C
degree-pattern (fronted-object _ _ _ v) = pattern-of v
degree-pattern (fronted-manner _ _ v) = pattern-of v

-- A linked sentence has two local patterns. Select the main/first
-- clause here, irrespective of whether a subordinate clause is fronted.
main-pattern : Analysis → Pattern
main-pattern (written (imperative (command _ _ _ v)) _ _) = pattern-of v
main-pattern (written (direct-speech _ _ _ _) _ _) = other
main-pattern (written (clause-relative _ v _ _) _ _) = pattern-of v
main-pattern (written (with-ever _ v _ _ _) _ _) = pattern-of v
main-pattern (written (exclamation _ b) _ _) = degree-pattern b
main-pattern (written (short-exclamation _ _) _ _) = other
main-pattern (written (adverbial-question (adverb-site _ _ v _)) _ _) = pattern-of v
main-pattern (written (adverbial-question (be-site _ _ _)) _ _) = other
main-pattern (written (how-question _ _ b) _ _) = degree-pattern b
main-pattern (written (correlative _ _) _ _) = other
main-pattern (written (simple _ v) _ _) = pattern-of v
main-pattern (written (supplemented _ v _) _ _) = pattern-of v
main-pattern (written (frequent _ _ v) _ _) = pattern-of v
main-pattern (written (cleft _ _ _) _ _) = SVC noun-C
main-pattern (written (wh-query b) _ _) with wh-dependency b
... | subject-site v = pattern-of v
... | object-site _ _ v = pattern-of v
main-pattern (written (linked _ v _ _ _ _) _ _) = pattern-of v

degree-readings : ∀ {p} → Mood → DegreeBody p → List ModalReading
degree-readings m (fronted-object _ _ i v) = modal-readings m i v
degree-readings m (fronted-manner _ i v) = modal-readings m i v
degree-readings _ _ = []

-- As for main-pattern, return the matrix / first clause. Spelling
-- choices such as shouldn't do not change the candidate meanings.
clause-readings : (s : Sentence) → ClauseForm s → List ModalReading
clause-readings (imperative _) _ = []
clause-readings (direct-speech _ _ _ _) _ = []
clause-readings (clause-relative _ v _ _) (commenting i) = modal-readings declarative i v
clause-readings (with-ever _ v _ _ _) (ever-order _ i _) = modal-readings declarative i v
clause-readings (exclamation _ b) _ = degree-readings declarative b
clause-readings (short-exclamation _ _) _ = []
clause-readings (adverbial-question (adverb-site _ _ v _)) (ask-adverb i) = modal-readings interrogative i v
clause-readings (adverbial-question (be-site _ _ _)) _ = []
clause-readings (how-question _ _ b) _ = degree-readings interrogative b
clause-readings (correlative _ _) paired = []
clause-readings (simple _ v) (utter m (clause i)) = modal-readings m i v
clause-readings (simple _ v) (initial-purpose i) = modal-readings declarative i v
clause-readings (simple _ v) (emphatic t _) = modal-readings declarative (simple-positive t) v
clause-readings (frequent _ _ v) (frequency-form _ i _) = modal-readings declarative i v
clause-readings (cleft _ _ _) (it-cleft _ _ _ _) = []
clause-readings (supplemented _ v _) (with-participle _ i) = modal-readings declarative i v
clause-readings (wh-query b) (ask i) with wh-dependency b
... | subject-site v = modal-readings interrogative i v
... | object-site _ _ v = modal-readings interrogative i v
clause-readings s@(linked _ v _ _ _ _) f@(connect i) = consequent-readings (condition-uses s f) i v
clause-readings s@(linked _ v _ _ _ _) f@(fronted i) = consequent-readings (condition-uses s f) i v
clause-readings s@(linked _ v _ _ _ _) f@(were-if _ i _ _) = consequent-readings (condition-uses s f) i v
clause-readings (linked _ v _ _ i _) (share-subject _) = modal-readings declarative i v
clause-readings (linked _ v _ _ i _) (elide-vp _ _ _) = modal-readings declarative i v

main-readings : Analysis → List ModalReading
main-readings (written s form _) = clause-readings s form
