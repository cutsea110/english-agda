{-# OPTIONS --safe #-}
module EmphaticCopula where
open import English.DSL
open import English.Clause

bad : ClauseForm (john does (copular happyA))
bad = emphatic present refl
