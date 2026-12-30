{-# OPTIONS --safe #-}
module CleftWhoBook where
open import English.DSL
open import English.Clause

bad : CleftMarker this-book (object-site direct mary read-gap)
bad = cleft-who refl
