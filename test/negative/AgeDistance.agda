{-# OPTIONS --safe #-}
module AgeDistance where
open import English.DSL

bad : VP referential closed
bad = difference (measure threeNum mileU) (age-scale older-age) nothing
