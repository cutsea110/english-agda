{-# OPTIONS --safe #-}
module PurposeWeather where
open import English.DSL

bad : Sentence
bad = mary does purpose-vp (sv-head departure) (extended-purpose soAs negative) simple-aspect rain
