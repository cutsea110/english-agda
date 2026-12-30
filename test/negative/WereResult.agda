{-# OPTIONS --safe #-}
module WereResult where
open import English.DSL
open import English.Linearize

bad : ClauseForm (linked john leave (subordinate ifC) mary
  (infl past positive no-modal simple-aspect) (copular tiredA))
bad = were-if after-main (infl present positive (with-modal willM) simple-aspect) refl refl
