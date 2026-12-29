{-# OPTIONS --safe #-}
module English.Morphology where

open import Agda.Builtin.String using (String) renaming (primStringAppend to infixr 5 _++_)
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
agreement (fixed _) = agr third singular
agreement (common {n = n} _ _ _) = agr third n
agreement (pro p) = Paradigm.features (paradigm p)

adjective-form : Adjective → String
adjective-form redA = "red"
adjective-form oldA = "old"
adjective-form carefulA = "careful"
adjective-form happyA = "happy"

private
  stem : ∀ {c} → Noun c → String
  stem bookN = "book"
  stem problemN = "problem"
  stem appleN = "apple"
  stem computerN = "computer"
  stem chairN = "chair"
  stem hospitalN = "hospital"
  stem dentistN = "dentist"
  stem personN = "person"
  stem riverN = "river"
  stem deerN = "deer"
  stem throneN = "throne"
  stem castleN = "castle"
  stem waterN = "water"

  plural-form : Noun count → String
  plural-form personN = "people"
  plural-form deerN = "deer"
  plural-form noun = stem noun ++ "s"

  -- The first pronounced word after the article determines a/an.
  article : Modifier → Noun count → String
  article (modified oldA) _ = "an "
  article plain appleN = "an "
  article _ _ = "a "

  modifier : Modifier → String
  modifier plain = ""
  modifier (modified a) = adjective-form a ++ " "

  nominal : ∀ {c n} → Determiner c n → Modifier → Noun c → String
  nominal thisD m x = "this " ++ modifier m ++ stem x
  nominal theD m x = "the " ++ modifier m ++ stem x
  nominal aD m x = article m x ++ modifier m ++ stem x
  nominal theseD m x = "these " ++ modifier m ++ plural-form x
  nominal thePluralD m x = "the " ++ modifier m ++ plural-form x
  nominal barePlural m x = modifier m ++ plural-form x
  nominal bareMass m x = modifier m ++ stem x

np-form : Case → NP referential → String
np-form nominative (pro p) = Paradigm.subject (paradigm p)
np-form accusative (pro p) = Paradigm.object (paradigm p)
np-form _ (fixed johnName) = "John"
np-form _ (fixed maryName) = "Mary"
np-form _ (fixed benName) = "Ben"
np-form _ (fixed patName) = "Pat"
np-form _ (fixed colorRed) = "the color red"
np-form _ (common d m x) = nominal d m x

private
  inflect : Tense → Agreement → String → String → String → String
  inflect past _ _ _ past-form = past-form
  inflect present (agr third singular) base suffix _ = base ++ suffix
  inflect present _ base _ _ = base

be-form : Tense → Agreement → String
be-form present (agr first singular) = "am"
be-form present (agr third singular) = "is"
be-form present _ = "are"
be-form past (agr second _) = "were"
be-form past (agr _ plural) = "were"
be-form past _ = "was"

unary-form : Tense → Agreement → Unary → String
unary-form t a leaveV = inflect t a "leave" "s" "left"
unary-form t a arriveV = inflect t a "arrive" "s" "arrived"
unary-form t a sleepV = inflect t a "sleep" "s" "slept"
unary-form t a favoriteColorV = be-form t a ++ " his favorite color"

transfer-form : ∀ {f} → Tense → Agreement → Transfer f → String
transfer-form t a showV = inflect t a "show" "s" "showed"
transfer-form t a giveV = inflect t a "give" "s" "gave"
transfer-form t a explainV = inflect t a "explain" "s" "explained"

binary-form : Tense → Agreement → Binary → String
binary-form t a mentionV = inflect t a "mention" "s" "mentioned"
binary-form t a readV = inflect t a "read" "s" "read"
binary-form t a examineV = inflect t a "examine" "s" "examined"
binary-form t a fixV = inflect t a "fix" "es" "fixed"
binary-form t a thankV = inflect t a "thank" "s" "thanked"
binary-form t a eatV = inflect t a "eat" "s" "ate"
binary-form t a (transfer v) = transfer-form t a v

predicator-form : Tense → Agreement → ObjectPredicator → String
predicator-form t a makeV = inflect t a "make" "s" "made"
predicator-form t a keepV = inflect t a "keep" "s" "kept"
