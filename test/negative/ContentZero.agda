{-# OPTIONS --safe #-}
module ContentZero where
open import English.DSL
open import English.Clause

bad : NP referential
bad = with-content theD plain newsN (noun-clause zeroC refl mary (simple-positive past) (unary arriveV))
