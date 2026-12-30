{-# OPTIONS --safe #-}
module InvertedNot where
open import English.DSL
open import English.Clause

bad : ClauseForm (frequent neverAdv mary leave)
bad = frequency-form initial-position (infl present negative no-modal simple-aspect) refl
