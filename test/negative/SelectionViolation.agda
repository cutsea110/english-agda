{-# OPTIONS --safe #-}
module SelectionViolation where
open import English.DSL
-- Sentence type-checks, but the literal-appropriateness proof fails.
bad : Literal (the-color-red tries-to be-his-favorite-color)
bad = refl , refl
