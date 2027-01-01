{-# OPTIONS --safe #-}
module English.Adjectives where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)
open import English.Inventory using (enumerate)
open import English.Features
open import English.Features public using (Usage; permitted; excluded; undecided)

data Adjective : Set where
  redA oldA carefulA happyA tiredA famousA easyAdj difficultAdj : Adjective
  hungryA youngA goodA valuableA tallA wideA fastA badA bigA smallA beautifulA lateA : Adjective

-- All ordinary adjectives in this fragment are gradable. Obligatory
-- fields distinguish a negative decision from an unexamined use.
data ComparisonForms : Set where
  inflected-pair : String → String → ComparisonForms
  with-more : ComparisonForms

data ExtentUse : Set where
  absolute-and-difference difference-only : ExtentUse

data Measurement : Set where
  age-units length-units : ExtentUse → Measurement
  no-units units-undecided : Measurement

record AdjectiveEntry : Set where
  constructor lexeme
  field
    spelling : String
    grades : ComparisonForms
    argument : Argument
    as-state : Usage
    units : Measurement

-- A row describes a sense, not every possible use of its spelling.
-- For instance, careful as a manner description is not a temporary
-- state in the contrast with carefully. Selection is checked by Literal.
adjective-entry : Adjective → AdjectiveEntry
adjective-entry redA =
  lexeme "red" (inflected-pair "redder" "reddest") (arg theme physical) undecided no-units
adjective-entry oldA =
  lexeme "old" (inflected-pair "older" "oldest") (arg theme any) undecided (age-units absolute-and-difference)
adjective-entry carefulA =
  lexeme "careful" with-more (arg experiencer sentient) excluded no-units
adjective-entry happyA =
  lexeme "happy" (inflected-pair "happier" "happiest") (arg experiencer sentient) permitted no-units
adjective-entry tiredA =
  lexeme "tired" with-more (arg experiencer sentient) permitted no-units
adjective-entry famousA =
  lexeme "famous" with-more (arg theme any) undecided no-units
adjective-entry easyAdj =
  lexeme "easy" (inflected-pair "easier" "easiest") (arg theme any) undecided no-units
adjective-entry difficultAdj =
  lexeme "difficult" with-more (arg theme any) undecided no-units
adjective-entry hungryA =
  lexeme "hungry" (inflected-pair "hungrier" "hungriest") (arg experiencer sentient) permitted no-units
adjective-entry youngA =
  lexeme "young" (inflected-pair "younger" "youngest") (arg theme any) undecided (age-units difference-only)
adjective-entry goodA =
  lexeme "good" (inflected-pair "better" "best") (arg theme any) undecided no-units
adjective-entry valuableA =
  lexeme "valuable" with-more (arg theme any) undecided units-undecided
adjective-entry tallA =
  lexeme "tall" (inflected-pair "taller" "tallest") (arg theme physical) undecided (length-units absolute-and-difference)
adjective-entry wideA =
  lexeme "wide" (inflected-pair "wider" "widest") (arg theme physical) undecided (length-units absolute-and-difference)
adjective-entry fastA =
  lexeme "fast" (inflected-pair "faster" "fastest") (arg theme any) undecided units-undecided
adjective-entry badA =
  lexeme "bad" (inflected-pair "worse" "worst") (arg theme any) undecided no-units
adjective-entry bigA =
  lexeme "big" (inflected-pair "bigger" "biggest") (arg theme any) undecided units-undecided
adjective-entry smallA =
  lexeme "small" (inflected-pair "smaller" "smallest") (arg theme any) undecided units-undecided
adjective-entry beautifulA =
  lexeme "beautiful" with-more (arg theme any) undecided no-units

adjective-entry lateA =
  lexeme "late" (inflected-pair "later" "latest") (arg theme any) undecided units-undecided

adjectives : List Adjective
adjectives = enumerate Adjective

adjectiveFrame : Adjective → Argument
adjectiveFrame a = AdjectiveEntry.argument (adjective-entry a)

state-use : Adjective → Usage
state-use a = AdjectiveEntry.as-state (adjective-entry a)

measurement : Adjective → Measurement
measurement a = AdjectiveEntry.units (adjective-entry a)
