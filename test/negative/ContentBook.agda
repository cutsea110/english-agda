{-# OPTIONS --safe #-}
module ContentBook where
open import English.DSL
open import English.Clause

bad : NP referential
bad = with-content theD plain bookN (noun-clause thatC refl mary (simple-positive past) (unary arriveV))
