{-# OPTIONS --safe #-}
module ParticlePronoun where
open import English.DSL

bad : Sentence
bad = mary does particle-first pickUpV (pro itP) refl
