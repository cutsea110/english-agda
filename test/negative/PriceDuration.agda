{-# OPTIONS --safe #-}
module PriceDuration where
open import English.DSL

bad : VP referential closed
bad = measure-complement costV (measure tenNum hourU)
