{-# OPTIONS --safe #-}
module ExtrapositionObject where
open import English.DSL

bad : Sentence
bad = mary does (extrapose-o findIt (pro itP) (delayed-to easyClause implicit-subject simple-aspect sleep))
