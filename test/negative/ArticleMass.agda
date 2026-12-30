{-# OPTIONS --safe #-}
module ArticleMass where
open import English.DSL

bad : NP referential
bad = article-noun (tooArt goodA) newsN
