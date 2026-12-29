{-# OPTIONS --safe #-}
module Positive where

open import Agda.Builtin.List using ([]; _∷_)
open import English.DSL
open import English.Linearize
open import English.Parse

-- One tree determines both the word order and the semantic arguments.
reading-example : Sentence
reading-example = john does (read-book this-book)

reading-text : linearize reading-example present-affirmative ≡ "John reads this book."
reading-text = refl

reading-roles : ∀ ρ → meaning ρ reading-example ≡ two readV johnE bookE
reading-roles ρ = refl

reading-literal : ∀ ρ → Literal ρ reading-example
reading-literal ρ = refl , refl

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

sleeping-literal : ∀ ρ → Literal ρ (john does sleep)
sleeping-literal ρ = refl

-- Changing only the subject keeps the word order but can violate selection.
sleeping-book : Sentence
sleeping-book = this-book does sleep

sleeping-book-text : linearize sleeping-book present-affirmative ≡ "This book sleeps."
sleeping-book-text = refl

no-literal-sleeping-book : ∀ ρ → Literal ρ sleeping-book → ⊥
no-literal-sleeping-book ρ ()

-- The same lexeme heP surfaces as "him" in object position and "He" as subject.
she-examines i-examine they-examine : Sentence
she-examines = pro sheP does (examine (pro heP))
i-examine = pro iP does (examine (pro heP))
they-examine = pro theyP does (examine (pro heP))

she-text : linearize she-examines present-affirmative ≡ "She examines him."
she-text = refl

i-text : linearize i-examine present-affirmative ≡ "I examine him."
i-text = refl

they-text : linearize they-examine present-affirmative ≡ "They examine him."
they-text = refl

reversed-text : linearize (pro heP does (examine (pro sheP))) present-affirmative ≡
                "He examines her."
reversed-text = refl

first-person-be : linearize (pro iP does be-careful) present-affirmative ≡ "I am careful."
first-person-be = refl

plural-be : linearize (pro theyP does be-careful) present-affirmative ≡ "They are careful."
plural-be = refl

-- Interpretation supplies the referents. Generation needs no assignment.
pronoun-roles : ∀ ρ → meaning ρ she-examines ≡ two examineV (ρ sheP) (ρ heP)
pronoun-roles ρ = refl

pronoun-control : ∀ ρ → meaning ρ (pro sheP persuades pro heP to leave) ≡
                  oc persuadeV (ρ sheP) (ρ heP) (one leaveV (ρ heP))
pronoun-control ρ = refl

-- Referential "it" can denote either the deer or the book in our model.
it-refers-to : Entity → Context
it-refers-to x itP = x
it-refers-to x _ = personE

it-sleeps : Sentence
it-sleeps = pro itP does sleep

deer-sleeps : Literal (it-refers-to deerE) it-sleeps
deer-sleeps = refl

book-cannot-sleep : Literal (it-refers-to bookE) it-sleeps → ⊥
book-cannot-sleep ()

-- Compare complete candidate lists, including the evidence for re-generation.
UniqueRoundTrip : (s : Sentence) → DeclarativeForm s → Set
UniqueRoundTrip s form = parse (linearize s form) ≡ analyses (analysis s form ∷ [])

she-round-trip : UniqueRoundTrip she-examines present-affirmative
she-round-trip = refl

i-round-trip : UniqueRoundTrip i-examine present-affirmative
i-round-trip = refl

they-round-trip : UniqueRoundTrip they-examine present-affirmative
they-round-trip = refl

book-round-trip : UniqueRoundTrip reading-example present-affirmative
book-round-trip = refl

-- Parsing does not consult Literal.
sleeping-book-round-trip : UniqueRoundTrip sleeping-book present-affirmative
sleeping-book-round-trip = refl

copula-round-trip : UniqueRoundTrip (pro iP does be-careful) present-affirmative
copula-round-trip = refl

referential-it : parse "It sleeps." ≡ analyses (analysis it-sleeps present-affirmative ∷ [])
referential-it = refl

ambiguous-you : parse "You examine him." ≡ analyses
  (analysis (pro youSgP does (examine (pro heP))) present-affirmative ∷
   analysis (pro youPlP does (examine (pro heP))) present-affirmative ∷ [])
ambiguous-you = refl

-- Each minimal change leaves only known words but no matching tree.
plural-mismatch : parse "They examines him." ≡ analyses []
plural-mismatch = refl

singular-mismatch : parse "She examine him." ≡ analyses []
singular-mismatch = refl

subject-case-mismatch : parse "Her examines him." ≡ analyses []
subject-case-mismatch = refl

object-case-mismatch : parse "She examines he." ≡ analyses []
object-case-mismatch = refl

unknown-verb : parse "She glorps him." ≡ unknown-word "glorps"
unknown-verb = refl

missing-object : parse "She examines." ≡ analyses []
missing-object = refl

extra-object : parse "She sleeps him." ≡ analyses []
extra-object = refl

missing-period : parse "She examines him" ≡ analyses []
missing-period = refl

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

well-selected : ∀ ρ → Literal ρ (mary does (thank john))
well-selected ρ = refl , refl

animal-object : ∀ ρ → Literal ρ (mary does (thank deer))
animal-object ρ = refl , refl

raising-selection : ∀ ρ → Literal ρ strange-but-raising
raising-selection ρ = refl

control-selection : ∀ ρ → Literal ρ subject-control-example
control-selection ρ = refl , refl

tough-selection : ∀ ρ → Literal ρ tough-active
tough-selection ρ = refl , refl

-- Impossibility proofs, rather than just examples of failed compilation.
no-closed-gap : NonSubject closed → ⊥
no-closed-gap ()

no-red-control : ∀ ρ → Literal ρ strange-but-grammatical → ⊥
no-red-control ρ (() , _)

no-throne-thanking : ∀ ρ → Literal ρ (mary does (thank throne)) → ⊥
no-throne-thanking ρ (_ , ())

-- Meaning-preservation diagnostics. Equality concerns our symbolic meaning,
-- not all pragmatic/temporal differences in natural language.
raising-voice : ∀ ρ →
  meaning ρ (dentist is-likely-to (examine pat)) ≡
  meaning ρ (pat is-likely-to (be-examined-by dentist))
raising-voice ρ = refl

object-raising-voice : ∀ ρ →
  meaning ρ (mary expects dentist to (examine pat)) ≡
  meaning ρ (mary expects pat to (be-examined-by dentist))
object-raising-voice ρ = refl

control-voice-differs : ∀ ρ →
  meaning ρ (dentist is-eager-to (examine pat)) ≡
  meaning ρ (pat is-eager-to (be-examined-by dentist)) → ⊥
control-voice-differs ρ ()

object-control-voice-differs : ∀ ρ →
  meaning ρ (mary persuades dentist to (examine pat)) ≡
  meaning ρ (mary persuades pat to (be-examined-by dentist)) → ⊥
object-control-voice-differs ρ ()

-- An open dependency can cross an intervening object controller.
nested : Sentence
nested = this-book is-hard-to (persuade john to read-gap)

nested-roles : ∀ ρ →
  meaning ρ nested ≡ difficulty hardA (oc persuadeV personE johnE (two readV johnE bookE))
nested-roles ρ = refl

nested-control-under-raising : ∀ ρ →
  meaning ρ (john seems-to (try-to leave)) ≡ sr seemV (sc tryV johnE (one leaveV johnE))
nested-control-under-raising ρ = refl

passive-and-active-degree : ∀ ρ →
  meaning ρ degree-passive ≡ meaning ρ degree-active
passive-and-active-degree ρ = refl

tough-roles : ∀ ρ →
  meaning ρ tough-active ≡ difficulty difficultA (classroom (two mentionV personE problemE))
tough-roles ρ = refl

-- The implicit patient is admitted to the hospital.
passive-prep-roles : ∀ ρ →
  meaning ρ tough-passive-preposition ≡ difficulty difficultA (admission personE hospitalE)
passive-prep-roles ρ = refl

no-inanimate-persuadee : ∀ ρ → Literal ρ (mary persuades computer to be-careful) → ⊥
no-inanimate-persuadee ρ (_ , (() , _))

-- Lower selection restrictions remain visible through raising.
no-inanimate-sleeper : ∀ ρ → Literal ρ (this-book seems-to sleep) → ⊥
no-inanimate-sleeper ρ ()
