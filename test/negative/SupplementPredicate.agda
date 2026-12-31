{-# OPTIONS --safe #-}
module SupplementPredicate where
open import English.DSL
open import English.Clause

bad : NP referential
bad = relative-np supplementary (common-head theD plain manN) (simple-positive past)
        (predicative thatC (pro heP))
