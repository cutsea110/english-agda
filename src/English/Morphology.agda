{-# OPTIONS --safe #-}
module English.Morphology where

open import Agda.Builtin.String using (String; primStringAppend)
open import English.Lexicon

private
  record Paradigm : Set where
    constructor forms
    field
      features : Agreement
      subject object : String

  paradigm : Pronoun → Paradigm
  paradigm iP     = forms (agr first  singular) "I"    "me"
  paradigm youSgP = forms (agr second singular) "you"  "you"
  paradigm heP    = forms (agr third  singular) "he"   "him"
  paradigm sheP   = forms (agr third  singular) "she"  "her"
  paradigm itP    = forms (agr third  singular) "it"   "it"
  paradigm weP    = forms (agr first  plural)   "we"   "us"
  paradigm youPlP = forms (agr second plural)   "you"  "you"
  paradigm theyP  = forms (agr third  plural)   "they" "them"

agreement : NP referential → Agreement
agreement (ref _) = agr third singular
agreement (pro p) = Paradigm.features (paradigm p)

np-form : Case → NP referential → String
np-form nominative (pro p) = Paradigm.subject (paradigm p)
np-form accusative (pro p) = Paradigm.object (paradigm p)
np-form _ (ref johnE) = "John"
np-form _ (ref maryE) = "Mary"
np-form _ (ref benE) = "Ben"
np-form _ (ref dentistE) = "the dentist"
np-form _ (ref patE) = "Pat"
np-form _ (ref personE) = "a person"
np-form _ (ref problemE) = "this problem"
np-form _ (ref bookE) = "this book"
np-form _ (ref computerE) = "the computer"
np-form _ (ref hospitalE) = "the hospital"
np-form _ (ref chairE) = "the chair"
np-form _ (ref riverE) = "the river"
np-form _ (ref redE) = "the color red"
np-form _ (ref appleE) = "the apple"
np-form _ (ref deerE) = "the deer"
np-form _ (ref throneE) = "the throne"
np-form _ (ref castleE) = "the castle"

private
  inflect : Agreement → String → String → String
  inflect (agr third singular) stem suffix = primStringAppend stem suffix
  inflect _ stem _ = stem

  be : Agreement → String
  be (agr first singular) = "am"
  be (agr third singular) = "is"
  be _ = "are"

unary-present : Agreement → Unary → String
unary-present a leaveV = inflect a "leave" "s"
unary-present a arriveV = inflect a "arrive" "s"
unary-present a sleepV = inflect a "sleep" "s"
unary-present a carefulV = primStringAppend (be a) " careful"
unary-present a favoriteColorV = primStringAppend (be a) " his favorite color"

binary-present : Agreement → Binary → String
binary-present a mentionV = inflect a "mention" "s"
binary-present a readV = inflect a "read" "s"
binary-present a examineV = inflect a "examine" "s"
binary-present a fixV = inflect a "fix" "es"
binary-present a thankV = inflect a "thank" "s"
binary-present a eatV = inflect a "eat" "s"
