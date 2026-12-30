{-# OPTIONS --safe #-}
module PastParticipleActive where
open import English.DSL

bad : PostParticiple
bad = past-modifier sleep refl
