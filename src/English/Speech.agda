{-# OPTIONS --safe #-}
module English.Speech where

open import Agda.Builtin.List using (List; []; _∷_)
open import English.Syntax
open import English.Clause using (degree-inflection)

-- Infer possible original inflections from an indirect report. These
-- are alternatives for comparing reports, never a filter on parsing.
data TenseUse : Set where
  retained backshift still-current : TenseUse

data Source : Set where
  source : TenseUse → Inflection → Source

sources : Tense → Inflection → List Source
sources present i = source retained i ∷ []
sources past i@(infl present p no-modal a) = source still-current i ∷ []
sources past i@(infl past p no-modal a) =
  source backshift (infl present p no-modal a) ∷ earlier a
  where
  earlier : Aspect → List Source
  earlier perfect = source backshift (infl past p no-modal simple-aspect) ∷ source retained i ∷ []
  earlier perfect-progressive = source backshift (infl past p no-modal progressive) ∷ source retained i ∷ []
  earlier _ = source retained i ∷ []
sources past i@(infl past p (with-modal m) a) =
  source backshift (infl present p (with-modal m) a) ∷ source retained i ∷ []
sources past i@(infl present p (with-modal willM) a) = source still-current i ∷ []
sources past i@(infl present p (with-modal canM) a) = source still-current i ∷ []
sources past i@(infl present p (with-modal mayM) a) = source still-current i ∷ []
sources past i = source retained i ∷ []

-- Find the content of a report at the current finite clause. A time
-- modifier can attach to the reporting VP as well as to its content.
report-inflection : ∀ {k g} → VP k g → Maybe Inflection
report-inflection (situated v _) = report-inflection v
report-inflection (timed v _) = report-inflection v
report-inflection (recurring v _) = report-inflection v
report-inflection (lasting v _ _) = report-inflection v
report-inflection (declarative-clause sayV _ _ i _) = just i
report-inflection (tell-that _ _ _ i _) = just i
report-inflection (polar-clause askV _ _ i _) = just i
report-inflection (wh-complement askV i _) = just i
report-inflection (adverb-clause askV i _) = just i
report-inflection (how-clause askV _ _ b) = just (degree-inflection b)
report-inflection _ = nothing

-- The reporting time and place can change independently. The choices
-- below express a reading in which both reports pick out the same site
-- and time. They do not identify an arbitrary "there" with "here".
data Anchor : Set where
  shared changed : Anchor

reported-place : Anchor → PlaceWord → PlaceWord
reported-place changed hereAdv = thereAdv
reported-place _ p = p

reported-time : Anchor → TimeWord → TimeWord
reported-time changed nowAdv = thenAdv
reported-time _ w = w
