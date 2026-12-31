{-# OPTIONS --safe #-}
module FreeRelativeFilled where
open import English.DSL
open import English.Clause

bad : NP referential
bad = free-relative what (simple-positive present) (object-site direct mary (read-book this-book))
