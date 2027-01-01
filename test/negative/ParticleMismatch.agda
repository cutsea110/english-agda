{-# OPTIONS --safe #-}
module ParticleMismatch where
open import English.DSL

bad : ParticleVerb
bad = paired offPart (licensed-use pickL refl)
