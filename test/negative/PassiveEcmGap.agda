{-# OPTIONS --safe #-}
module PassiveEcmGap where
open import English.DSL

bad : Sentence
bad = mary does (passive-ecm believeV implicit-agent perfect read-gap)
