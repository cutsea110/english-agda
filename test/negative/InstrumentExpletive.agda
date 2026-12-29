{-# OPTIONS --safe #-}
module InstrumentExpletive where
open import English.DSL
bad : Sentence
bad = mary does (with-instrument (examine john) it)
