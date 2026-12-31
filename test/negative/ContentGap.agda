{-# OPTIONS --safe #-}
module ContentGap where
open import English.DSL
open import English.Clause

bad : NP referential
bad = with-content theD plain newsN (noun-clause thatC refl mary (simple-positive past) (object-gap hearV))
