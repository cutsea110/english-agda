{-# OPTIONS --safe #-}
module WereLexical where
open import English.DSL
open import English.Linearize

bad : ClauseForm (linked john leave (subordinate ifC) mary
  (infl past positive no-modal simple-aspect) sleep)
bad = were-if before-main (infl past positive (with-modal willM) simple-aspect) refl refl
