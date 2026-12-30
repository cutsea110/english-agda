{-# OPTIONS --safe #-}
module ParticipleGap where
open import English.DSL

bad : PostParticiple
bad = ing-modifier simple-ing (object-gap examineV)
