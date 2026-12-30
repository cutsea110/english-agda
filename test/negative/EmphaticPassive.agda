{-# OPTIONS --safe #-}
module EmphaticPassive where
open import English.DSL
open import English.Clause

bad : ClauseForm (this-book does (passive readV))
bad = emphatic past refl
