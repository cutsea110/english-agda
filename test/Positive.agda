{-# OPTIONS --safe #-}
module Positive where

open import English.DSL
open import English.Linearize

-- One tree determines both the word order and the semantic arguments.
reading-example : Sentence
reading-example = john does (read-book this-book)

reading-text : linearize reading-example present-affirmative ≡ "John reads this book."
reading-text = refl

reading-roles : meaning reading-example ≡ two readV johnE bookE
reading-roles = refl

reading-literal : Literal reading-example
reading-literal = refl , refl

examining-text : linearize (mary does (examine pat)) present-affirmative ≡ "Mary examines Pat."
examining-text = refl

fixing-text : linearize (dentist does (fix computer)) present-affirmative ≡
              "The dentist fixes the computer."
fixing-text = refl

copular-text : linearize (the-color-red does be-his-favorite-color) present-affirmative ≡
               "The color red is his favorite color."
copular-text = refl

sleeping-text : linearize (john does sleep) present-affirmative ≡ "John sleeps."
sleeping-text = refl

sleeping-literal : Literal (john does sleep)
sleeping-literal = refl

-- Changing only the subject keeps the word order but can violate selection.
sleeping-book : Sentence
sleeping-book = this-book does sleep

sleeping-book-text : linearize sleeping-book present-affirmative ≡ "This book sleeps."
sleeping-book-text = refl

no-literal-sleeping-book : Literal sleeping-book → ⊥
no-literal-sleeping-book ()

subject-control-example : Sentence
subject-control-example = john tries-to leave

subject-raising-example : Sentence
subject-raising-example = john seems-to leave

-- Raising is grammatical but outside the current generator.
no-raising-form : DeclarativeForm subject-raising-example → ⊥
no-raising-form (present-affirmative {{()}})

weather-example : Sentence
weather-example = it seems-to rain

existence-example : Sentence
existence-example = there is-likely-to be-a-problem

object-control-example : Sentence
object-control-example = mary persuades john to leave

object-raising-example : Sentence
object-raising-example = mary expects john to leave

object-weather-example : Sentence
object-weather-example = mary expects it to rain

object-existence-example : Sentence
object-existence-example = mary believes there to be-a-problem

-- The motivating contrast: the middle (bad) case is in negative/.
tough-active : Sentence
tough-active = this-problem is-difficult-to mention-gap in-this-class

degree-passive : Sentence
degree-passive = this-problem is-too-difficult-to be-mentioned in-this-class

degree-active : Sentence
degree-active = this-problem is-too-difficult-to mention-gap in-this-class

tough-preposition : Sentence
tough-preposition = chair is-easy-to sit-on-gap

tough-passive-preposition : Sentence
tough-passive-preposition = hospital is-difficult-to be-admitted-to-gap

-- Unlike syntax, default semantic appropriateness is an optional judgment.
strange-but-grammatical : Sentence
strange-but-grammatical = the-color-red tries-to be-his-favorite-color

strange-but-raising : Sentence
strange-but-raising = the-color-red seems-to be-his-favorite-color

well-selected : Literal (mary does (thank john))
well-selected = refl , refl

animal-object : Literal (mary does (thank deer))
animal-object = refl , refl

raising-selection : Literal strange-but-raising
raising-selection = refl

control-selection : Literal subject-control-example
control-selection = refl , refl

tough-selection : Literal tough-active
tough-selection = refl , refl

-- Impossibility proofs, rather than just examples of failed compilation.
no-closed-gap : NonSubject closed → ⊥
no-closed-gap ()

no-red-control : Literal strange-but-grammatical → ⊥
no-red-control (() , _)

no-throne-thanking : Literal (mary does (thank throne)) → ⊥
no-throne-thanking (_ , ())

-- Meaning-preservation diagnostics. Equality concerns our symbolic meaning,
-- not all pragmatic/temporal differences in natural language.
raising-voice :
  meaning (dentist is-likely-to (examine pat)) ≡
  meaning (pat is-likely-to (be-examined-by dentist))
raising-voice = refl

object-raising-voice :
  meaning (mary expects dentist to (examine pat)) ≡
  meaning (mary expects pat to (be-examined-by dentist))
object-raising-voice = refl

control-voice-differs :
  meaning (dentist is-eager-to (examine pat)) ≡
  meaning (pat is-eager-to (be-examined-by dentist)) → ⊥
control-voice-differs ()

object-control-voice-differs :
  meaning (mary persuades dentist to (examine pat)) ≡
  meaning (mary persuades pat to (be-examined-by dentist)) → ⊥
object-control-voice-differs ()

-- An open dependency can cross an intervening object controller.
nested : Sentence
nested = this-book is-hard-to (persuade john to read-gap)

nested-roles :
  meaning nested ≡ difficulty hardA (oc persuadeV personE johnE (two readV johnE bookE))
nested-roles = refl

nested-control-under-raising :
  meaning (john seems-to (try-to leave)) ≡ sr seemV (sc tryV johnE (one leaveV johnE))
nested-control-under-raising = refl

passive-and-active-degree :
  meaning degree-passive ≡ meaning degree-active
passive-and-active-degree = refl

tough-roles :
  meaning tough-active ≡ difficulty difficultA (classroom (two mentionV personE problemE))
tough-roles = refl

-- The implicit patient is admitted to the hospital.
passive-prep-roles :
  meaning tough-passive-preposition ≡ difficulty difficultA (admission personE hospitalE)
passive-prep-roles = refl

no-inanimate-persuadee : Literal (mary persuades computer to be-careful) → ⊥
no-inanimate-persuadee (_ , (() , _))

-- Lower selection restrictions remain visible through raising.
no-inanimate-sleeper : Literal (this-book seems-to sleep) → ⊥
no-inanimate-sleeper ()
