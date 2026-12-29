{-# OPTIONS --safe #-}
module English.Morphology where

open import Agda.Builtin.String using (String; primStringAppend)
open import English.Lexicon

-- Each referential NP currently has one canonical, singular spelling.
np-form : NP referential → String
np-form (ref johnE) = "John"
np-form (ref maryE) = "Mary"
np-form (ref benE) = "Ben"
np-form (ref dentistE) = "the dentist"
np-form (ref patE) = "Pat"
np-form (ref personE) = "a person"
np-form (ref problemE) = "this problem"
np-form (ref bookE) = "this book"
np-form (ref computerE) = "the computer"
np-form (ref hospitalE) = "the hospital"
np-form (ref chairE) = "the chair"
np-form (ref riverE) = "the river"
np-form (ref redE) = "the color red"
np-form (ref appleE) = "the apple"
np-form (ref deerE) = "the deer"
np-form (ref throneE) = "the throne"
np-form (ref castleE) = "the castle"

private
  add-s : String → String
  add-s stem = primStringAppend stem "s"

-- Unary includes two fixed copular predicates.
unary-3sg : Unary → String
unary-3sg leaveV = add-s "leave"
unary-3sg arriveV = add-s "arrive"
unary-3sg sleepV = add-s "sleep"
unary-3sg carefulV = "is careful"
unary-3sg favoriteColorV = "is his favorite color"

binary-3sg : Binary → String
binary-3sg mentionV = add-s "mention"
binary-3sg readV = add-s "read"
binary-3sg examineV = add-s "examine"
binary-3sg fixV = primStringAppend "fix" "es"
binary-3sg thankV = add-s "thank"
binary-3sg eatV = add-s "eat"
