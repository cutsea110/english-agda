{-# OPTIONS --safe #-}
module LetPassive where
open import English.DSL

bad : VP referential closed
bad = passive-event letEvent refl implicit-agent whole leave
