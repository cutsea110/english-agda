{-# OPTIONS --safe #-}
module PhonePurposeGap where
open import English.DSL
open import English.Clause

bad : Sentence
bad = simple john (purpose-of (phone-head (just mary)) simple-aspect (object-gap examineV))
