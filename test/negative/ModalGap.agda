{-# OPTIONS --safe #-}
module ModalGap where
open import English.DSL

bad : Sentence
bad = mary does (raise-s haveToV read-gap)
