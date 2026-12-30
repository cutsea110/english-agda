{-# OPTIONS --safe #-}
module InfinitiveObjectFilled where
open import English.DSL

bad : ToModifier
bad = head-object direct implicit-subject simple-aspect (read-book this-book)
