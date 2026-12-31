{-# OPTIONS --safe #-}
module DistanceSleep where
open import English.DSL

bad : VP referential closed
bad = over-distance sleepV refl bare-span (measure threeNum mileU)
