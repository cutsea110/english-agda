{-# OPTIONS --safe #-}
module ExclamationHowever where
open import English.DSL

bad : Sentence
bad = short-exclamation (howeverArt difficultAdj problemN) refl
