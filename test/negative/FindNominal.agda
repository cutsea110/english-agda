{-# OPTIONS --safe #-}
module FindNominal where
open import English.DSL

bad : VP referential closed
bad = object-nominal findV john mary
