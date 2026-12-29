{-# OPTIONS --safe #-}
module FiniteAfterDo where
open import English.Clause
bad : Chain finite
bad = support ▹ main finite
