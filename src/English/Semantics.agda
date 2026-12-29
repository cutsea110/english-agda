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

module _ (ρ : Context) where
  entity : NP referential → Entity
  entity (fixed johnName) = johnE
  entity (fixed maryName) = maryE
  entity (fixed benName) = benE
  entity (fixed patName) = patE
  entity (fixed colorRed) = redE
  entity (common _ _ noun) = noun-entity noun
  entity (pro p) = ρ p

  vp-meaning : ∀ {k} → NP k → VP k closed → Proposition
  vp-meaning x (unary v) = one v (entity x)
  vp-meaning x (copular a) = property a (entity x)
  vp-meaning it rain = raining
  vp-meaning there be-a-problem = existing-problem
  vp-meaning x (transitive v y) = two v (entity x) (entity y)
  vp-meaning x (double-object v y z) = three v (entity x) (entity y) (entity z)
  vp-meaning x (to-dative v z y) = three v (entity x) (entity y) (entity z)
  vp-meaning x (object-predicate v y a) = object-property v (entity x) (entity y) a
  vp-meaning x (passive v) = two v personE (entity x)
  vp-meaning x (passive-by v y) = two v (entity y) (entity x)
  vp-meaning x (with-prep v y) = pp v (entity x) (entity y)
  vp-meaning x (admitted-to y) = admission (entity x) (entity y)
  vp-meaning x (raise-s r v) = sr r (vp-meaning x v)
  vp-meaning x (control-s c v) = sc c (entity x) (vp-meaning x v)
  vp-meaning x (raise-o r y v) = orise r (entity x) (vp-meaning y v)
  vp-meaning x (control-o c y v) = oc c (entity x) (entity y) (vp-meaning y v)
  vp-meaning x (in-class v) = classroom (vp-meaning x v)

  generic-reading : ∀ {g} → NonSubject g → NP referential →
                    VP referential g → Proposition
  generic-reading e x v = vp-meaning (ref personE) (fill-gap e x v)

  degree-reading : ∀ {g} → NP referential → VP referential g → Proposition
  degree-reading {closed} x v = vp-meaning x v
  degree-reading {direct-object} x v = generic-reading direct x v
  degree-reading {prep-object} x v = generic-reading prep x v

  meaning : Sentence → Proposition
  meaning (simple x v) = vp-meaning x v
  meaning (tough a e x v) = difficulty a (generic-reading e x v)
  meaning (degree a x v) = excessive a (entity x) (degree-reading x v)

  interpret : (s : Sentence) → ClauseForm s → ClauseMeaning
  interpret (simple x v) (utter m (clause i)) = clause-meaning m i (vp-meaning x v)

  Literal : Sentence → Set
  Literal s = Appropriate (meaning s)
