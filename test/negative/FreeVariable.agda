{-# OPTIONS --safe #-}
module FreeVariable where
open import English.Scope
bad : Term 0
bad = bound (here {0})
