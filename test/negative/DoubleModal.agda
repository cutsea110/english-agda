{-# OPTIONS --safe #-}
module DoubleModal where
open import English.Clause

bad : Chain finite
bad = modal mustM ▹ modal canM ▹ main bare
