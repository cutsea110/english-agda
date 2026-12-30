{-# OPTIONS --safe #-}
module DepictiveGap where
open import English.DSL

bad : Sentence
bad = john does (depictive (object-gap examineV) (secondary-adj tiredA tired-state))
