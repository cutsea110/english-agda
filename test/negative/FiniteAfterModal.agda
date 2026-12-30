{-# OPTIONS --safe #-}
module FiniteAfterModal where
open import English.Clause

-- In "I'll read ...", will still selects a bare infinitive.
bad : Chain finite
bad = modal willM ▹ main finite
