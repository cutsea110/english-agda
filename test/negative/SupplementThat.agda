{-# OPTIONS --safe #-}
module SupplementThat where
open import English.DSL
open import English.Clause

bad : NP referential
bad = relative-np supplementary (name-head johnName) (simple-positive present)
        (marked thatR (subject-site sleep))
