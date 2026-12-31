{-# OPTIONS --safe #-}
module SupplementZero where
open import English.DSL
open import English.Clause

bad : NP referential
bad = relative-np supplementary (name-head johnName) (simple-positive present)
        (contact direct mary (object-gap knowObjectV))
