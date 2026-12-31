{-# OPTIONS --safe #-}
module QuoteGap where
open import English.DSL
open import English.Clause

bad : Quotation
bad = quote-statement mary (simple-positive present) (object-gap examineV)
