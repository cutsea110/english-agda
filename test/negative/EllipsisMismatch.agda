{-# OPTIONS --safe #-}
module EllipsisMismatch where
open import English.DSL
open import English.Clause
bad : ClauseForm (linked john sleep (coordinate andC) mary
  (infl present positive no-modal simple-aspect) leave)
bad = elide-vp present no-modal simple-aspect
