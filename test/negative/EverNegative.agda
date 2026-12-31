{-# OPTIONS --safe #-}
module EverNegative where
open import English.DSL
open import English.Clause

bad : MainLicense (just neverAdv) (infl present negative no-modal simple-aspect)
bad = positive-main refl
