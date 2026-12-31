{-# OPTIONS --safe #-}
module EverMatrixGap where
open import English.DSL
open import English.Clause

bad : Sentence
bad = with-ever mary (object-gap examineV) nothing suffix-ever
  (nominal-ever what (simple-positive present) (subject-site (unary happenV)))
