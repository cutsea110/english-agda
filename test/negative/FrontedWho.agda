{-# OPTIONS --safe #-}
module FrontedWho where
open import English.DSL
open import English.Clause

bad : NP referential
bad = relativized theD plain teacherN (simple-positive past)
        (fronted-pp nonpersonal talkToV simple-path mary)
