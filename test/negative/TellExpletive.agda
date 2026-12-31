{-# OPTIONS --safe #-}
module TellExpletive where
open import English.DSL
open import English.Clause

bad : Sentence
bad = simple john (tell-that it thatC mary (simple-positive past) leave)
