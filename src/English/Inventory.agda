{-# OPTIONS --safe #-}
module English.Inventory where

open import Agda.Builtin.List
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit

-- At type-check time expand a finite enumeration into the ordinary
-- list of its constructors, in declaration order. Agda checks the
-- resulting list at the call site. No run-time reflection is needed.
private
  explicit : Term → Arg Term
  explicit = arg (arg-info visible (modality relevant quantity-ω))

  entries : List Name → Term
  entries [] = con (quote []) []
  entries (c ∷ cs) = con (quote _∷_) (explicit (con c []) ∷ explicit (entries cs) ∷ [])

macro
  enumerate : Name → Term → TC ⊤
  enumerate d target = bindTC (getDefinition d) build
    where
    build : Definition → TC ⊤
    build (data-type 0 cs) = unify target (entries cs)
    build _ = typeError (strErr "Expected an enumeration: " ∷ nameErr d ∷ [])
