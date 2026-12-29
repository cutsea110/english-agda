{-# OPTIONS --safe #-}
module English.Semantics where

open import English.Syntax public
open import English.Clause
open _×_

-- A symbolic meaning, not a truth evaluator. Voice is normalized for the
-- explicit-agent example fragment. The generic person is a simplifying
-- placeholder, NOT a complete account of existential/passive semantics.
data Proposition : Set where
  one : Unary → Entity → Proposition
  property : Adjective → Entity → Proposition
  two : Binary → Entity → Entity → Proposition
  -- Order is agent, recipient, theme in either dative construction.
  three : ∀ {f} → Transfer f → Entity → Entity → Entity → Proposition
  object-property : ObjectPredicator → Entity → Entity → Adjective → Proposition
  pp : PrepVerb → Entity → Entity → Proposition
  admission : Entity → Entity → Proposition
  raining existing-problem : Proposition
  classroom : Proposition → Proposition
  reported : ComplementPredicate finite-that → Entity → Inflection → Proposition → Proposition
  activity : ComplementPredicate gerund → Entity → GerundAspect → Proposition → Proposition
  aspectual : Aspect → Proposition → Proposition
  sr : SubjectRaiser → Proposition → Proposition
  sc : SubjectController → Entity → Proposition → Proposition
  orise : ObjectRaiser → Entity → Proposition → Proposition
  oc : ObjectController → Entity → Entity → Proposition → Proposition
  difficulty : ToughAdjective → Proposition → Proposition
  excessive : Gradable → Entity → Proposition → Proposition

-- Preserve the force and verbal features. Do-support and word order
-- leave no trace in the proposition.
record ClauseMeaning : Set where
  constructor clause-meaning
  field
    mood : Mood
    inflection : Inflection
    proposition : Proposition

-- A second judgment, deliberately NOT a condition on Sentence construction.
-- It represents the default literal reading in this finite ontology.
Appropriate : Proposition → Set
Appropriate (one v x) = Meets x (unaryFrame v)
Appropriate (property a x) = Meets x (adjectiveFrame a)
Appropriate (two v x y) = Meets x (fst (binaryFrame v)) × Meets y (snd (binaryFrame v))
Appropriate (three v x y z) = Appropriate (two (transfer v) x z) × Meets y (recipientFrame v)
Appropriate (object-property v x y a) =
  Meets x (fst (objectPredicateFrame v)) × Meets y (snd (objectPredicateFrame v)) ×
  Appropriate (property a y)
Appropriate (pp v x y) = Meets x (fst (prepFrame v)) × Meets y (snd (prepFrame v))
Appropriate (admission x y) = Meets x (arg patient animate) × Meets y (arg goal physical)
Appropriate raining = ⊤
Appropriate (classroom p) = Appropriate p
Appropriate (reported c x i p) = Meets x (complementFrame c) × Appropriate p
Appropriate (activity c x a p) = Meets x (complementFrame c) × Appropriate p
Appropriate (aspectual a p) = Appropriate p
Appropriate existing-problem = ⊤
Appropriate (sr r p) = Appropriate p
Appropriate (sc c x p) = Meets x (subjectControlFrame c) × Appropriate p
Appropriate (orise r x p) = Meets x (objectRaisingFrame r) × Appropriate p
Appropriate (oc c x y p) =
  Meets x (fst (objectControlFrame c)) × Meets y (snd (objectControlFrame c)) × Appropriate p
Appropriate (difficulty a p) = Appropriate p
Appropriate (excessive a x p) = Appropriate p

Context : Set
Context = Pronoun → Entity

-- One representative per head noun until we model quantification.
noun-entity : ∀ {c} → Noun c → Entity
noun-entity bookN = bookE
noun-entity problemN = problemE
noun-entity appleN = appleE
noun-entity computerN = computerE
noun-entity chairN = chairE
noun-entity hospitalN = hospitalE
noun-entity dentistN = dentistE
noun-entity personN = personE
noun-entity riverN = riverE
noun-entity deerN = deerE
noun-entity throneN = throneE
noun-entity castleN = castleE
noun-entity waterN = waterE

-- The filler follows the gap independently of the local subject.
Filler : Gap → Set
Filler closed = ⊤
Filler direct-object = NP referential
Filler prep-object = NP referential

supply : ∀ {g} → NonSubject g → NP referential → Filler g
supply direct x = x
supply prep x = x

infinitive-meaning : Aspect → Proposition → Proposition
infinitive-meaning simple-aspect p = p
infinitive-meaning a p = aspectual a p

module _ (ρ : Context) where
  entity : NP referential → Entity
  entity (fixed johnName) = johnE
  entity (fixed maryName) = maryE
  entity (fixed benName) = benE
  entity (fixed patName) = patE
  entity (fixed colorRed) = redE
  entity (common _ _ noun) = noun-entity noun
  entity (pro p) = ρ p

  -- Recursive calls always inspect the original subtree, including in Tough.
  read-vp : ∀ {k g} → NP k → VP k g → Filler g → Proposition
  read-vp x (unary v) _ = one v (entity x)
  read-vp x (copular a) _ = property a (entity x)
  read-vp it rain _ = raining
  read-vp there be-a-problem _ = existing-problem
  read-vp x (transitive v y) _ = two v (entity x) (entity y)
  read-vp x (double-object v y z) _ = three v (entity x) (entity y) (entity z)
  read-vp x (to-dative v z y) _ = three v (entity x) (entity y) (entity z)
  read-vp x (object-predicate v y a) _ = object-property v (entity x) (entity y) a
  read-vp x (passive v) _ = two v personE (entity x)
  read-vp x (passive-by v y) _ = two v (entity y) (entity x)
  read-vp x (with-prep v y) _ = pp v (entity x) (entity y)
  read-vp x (admitted-to y) _ = admission (entity x) (entity y)
  read-vp x (object-gap v) y = two v (entity x) (entity y)
  read-vp x (prep-gap v) y = pp v (entity x) (entity y)
  read-vp x admitted-to-gap y = admission (entity x) (entity y)
  read-vp x (that-clause c y i v) _ = reported c (entity x) i (read-vp y v tt)
  read-vp x (gerund-clause c a v) _ = activity c (entity x) a (read-vp x v tt)
  read-vp x (raise-s-with r a v) z = sr r (infinitive-meaning a (read-vp x v z))
  read-vp x (control-s-with c a v) z = sc c (entity x) (infinitive-meaning a (read-vp x v z))
  read-vp x (raise-o-with r y a v) z = orise r (entity x) (infinitive-meaning a (read-vp y v z))
  read-vp x (control-o-with c y a v) z =
    oc c (entity x) (entity y) (infinitive-meaning a (read-vp y v z))
  read-vp x (in-class v) z = classroom (read-vp x v z)
  read-vp x (be-tough a e v) _ = difficulty a (read-vp (ref personE) v (supply e x))
  read-vp x (be-degree {closed} a v) _ = excessive a (entity x) (read-vp x v tt)
  read-vp x (be-degree {direct-object} a v) _ = excessive a (entity x) (read-vp (ref personE) v x)
  read-vp x (be-degree {prep-object} a v) _ = excessive a (entity x) (read-vp (ref personE) v x)

  vp-meaning : ∀ {k} → NP k → VP k closed → Proposition
  vp-meaning x v = read-vp x v tt

  -- Compare with the original interpretation via prior saturation.
  fill-meaning : ∀ {k g} (s : NP k) (e : NonSubject g) x (v : VP k g) →
    read-vp s v (supply e x) ≡ vp-meaning s (fill-gap e x v)
  fill-meaning s direct x (object-gap v) = refl
  fill-meaning s prep x (prep-gap v) = refl
  fill-meaning s prep x admitted-to-gap = refl
  fill-meaning s e x (raise-s-with r a v) rewrite fill-meaning s e x v = refl
  fill-meaning s e x (control-s-with c a v) rewrite fill-meaning s e x v = refl
  fill-meaning s e x (raise-o-with r y a v) rewrite fill-meaning y e x v = refl
  fill-meaning s e x (control-o-with c y a v) rewrite fill-meaning y e x v = refl
  fill-meaning s e x (in-class v) rewrite fill-meaning s e x v = refl

  generic-reading : ∀ {g} → NonSubject g → NP referential →
                    VP referential g → Proposition
  generic-reading e x v = vp-meaning (ref personE) (fill-gap e x v)

  degree-reading : ∀ {g} → NP referential → VP referential g → Proposition
  degree-reading {closed} x v = vp-meaning x v
  degree-reading {direct-object} x v = generic-reading direct x v
  degree-reading {prep-object} x v = generic-reading prep x v

  meaning : Sentence → Proposition
  meaning (simple x v) = vp-meaning x v

  interpret : (s : Sentence) → ClauseForm s → ClauseMeaning
  interpret (simple x v) (utter m (clause i)) = clause-meaning m i (vp-meaning x v)

  Literal : Sentence → Set
  Literal s = Appropriate (meaning s)
