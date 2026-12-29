{-# OPTIONS --safe #-}
module Positive where

open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.String using (String)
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
UniqueRoundTrip : (s : Sentence) → ClauseForm s → Set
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

-- Check spelling as well as the complete tree recovered by the parser.
RoundTrip : (s : Sentence) → ClauseForm s → String → Set
RoundTrip s f text = (linearize s f ≡ text) × UniqueRoundTrip s f

singular-book : RoundTrip (this-book does (copular oldA)) present-affirmative
                "This book is old."
singular-book = refl , refl

plural-books : RoundTrip (these-books does (copular oldA)) present-affirmative
               "These books are old."
plural-books = refl , refl

plural-verb : RoundTrip (common theseD (modified oldA) personN does sleep)
              present-affirmative "These old people sleep."
plural-verb = refl , refl

wrong-determiner : parse "These book is old." ≡ analyses []
wrong-determiner = refl

wrong-agreement : parse "These books is old." ≡ analyses []
wrong-agreement = refl

past-plural : RoundTrip (these-books does (copular oldA)) past-affirmative
              "These books were old."
past-plural = refl , refl

-- With the same noun spelling, only agreement reveals the number here.
past-singular : RoundTrip (deer does (copular oldA)) past-affirmative "The deer was old."
past-singular = refl , refl

past-deer : RoundTrip (common thePluralD plain deerN does (copular oldA)) past-affirmative
            "The deer were old."
past-deer = refl , refl

indefinite-book : RoundTrip (john does (read-book (common aD (modified oldA) bookN)))
                  present-affirmative "John reads an old book."
indefinite-book = refl , refl

indefinite-apple : RoundTrip (mary does (eat (common aD (modified redA) appleN)))
                   present-affirmative "Mary eats a red apple."
indefinite-apple = refl , refl

wrong-article : parse "Mary eats an red apple." ≡ analyses []
wrong-article = refl

mass-subject : RoundTrip (common thisD plain waterN does (copular redA))
               present-affirmative "This water is red."
mass-subject = refl , refl

no-mass-plural : Determiner mass plural → ⊥
no-mass-plural ()

no-indefinite-water : parse "A water is red." ≡ analyses []
no-indefinite-water = refl

-- SVOO and the to-dative have different word orders and the same roles.
show-example explain-example : Sentence
show-example = john does (double-object showV mary the-problem)
explain-example = john does (to-dative explainV the-problem mary)

show-text : RoundTrip show-example past-affirmative "John showed Mary the problem."
show-text = refl , refl

show-to-text : RoundTrip (john does (to-dative showV the-problem mary))
               past-affirmative "John showed the problem to Mary."
show-to-text = refl , refl

explain-text : RoundTrip explain-example past-affirmative "John explained the problem to Mary."
explain-text = refl , refl

no-double-explain : parse "John explained Mary the problem." ≡ analyses []
no-double-explain = refl

give-text : RoundTrip (pro sheP does (double-object giveV (pro heP) these-books))
            past-affirmative "She gave him these books."
give-text = refl , refl

no-nominative-recipient : parse "She gave he these books." ≡ analyses []
no-nominative-recipient = refl

show-roles : ∀ ρ → meaning ρ show-example ≡ three showV johnE maryE problemE
show-roles ρ = refl

same-dative-roles : ∀ ρ (v : Transfer alternating) x y z →
  meaning ρ (x does (double-object v y z)) ≡ meaning ρ (x does (to-dative v z y))
same-dative-roles ρ v x y z = refl

show-literal : ∀ ρ → Literal ρ show-example
show-literal ρ = (refl , refl) , refl

raised-show : ∀ ρ → meaning ρ (john seems-to (double-object showV mary the-problem)) ≡
              sr seemV (meaning ρ show-example)
raised-show ρ = refl

no-book-recipient : ∀ ρ → Literal ρ (john does (double-object showV this-book the-problem)) → ⊥
no-book-recipient ρ (_ , ())

-- A subject complement predicates of the subject, an object complement of the object.
happy-mary : ∀ ρ → meaning ρ (mary does (copular happyA)) ≡ property happyA maryE
happy-mary ρ = refl

make-example : Sentence
make-example = john does (object-predicate makeV mary happyA)

make-text : RoundTrip make-example past-affirmative "John made Mary happy."
make-text = refl , refl

make-roles : ∀ ρ → meaning ρ make-example ≡ object-property makeV johnE maryE happyA
make-roles ρ = refl

make-literal : ∀ ρ → Literal ρ make-example
make-literal ρ = refl , (refl , refl)

keep-text : RoundTrip (mary does (object-predicate keepV (pro heP) happyA))
            past-affirmative "Mary kept him happy."
keep-text = refl , refl

no-object-complement : parse "John made Mary." ≡ analyses []
no-object-complement = refl

odd-object : RoundTrip (john does (object-predicate makeV this-book happyA))
             past-affirmative "John made this book happy."
odd-object = refl , refl

no-happy-book : ∀ ρ → Literal ρ (john does (object-predicate makeV this-book happyA)) → ⊥
no-happy-book ρ (_ , (_ , ()))

-- A past form can introduce ambiguity even with an unambiguous subject.
read-ambiguity : parse "I read these books." ≡ analyses
  (analysis (pro iP does (read-book these-books)) present-affirmative ∷
   analysis (pro iP does (read-book these-books)) past-affirmative ∷ [])
read-ambiguity = refl

-- The same clause supports a statement and a polar question.
reading-clause : Clause reading-example
reading-clause = clause (infl present positive no-modal simple-aspect)

reading-question : RoundTrip reading-example (question reading-clause)
                   "Does John read this book?"
reading-question = refl , refl

reading-negative : RoundTrip reading-example
  (statement (clause (infl present negative no-modal simple-aspect)))
  "John does not read this book."
reading-negative = refl , refl

question-content : ∀ ρ → interpret ρ reading-example (question reading-clause) ≡
  clause-meaning interrogative (infl present positive no-modal simple-aspect)
    (two readV johnE bookE)
question-content ρ = refl

negative-content : ∀ ρ → interpret ρ reading-example
  (statement (clause (infl present negative no-modal simple-aspect))) ≡
  clause-meaning declarative (infl present negative no-modal simple-aspect)
    (two readV johnE bookE)
negative-content ρ = refl

past-negative-question : RoundTrip (pro sheP does (examine (pro heP)))
  (question (clause (infl past negative no-modal simple-aspect))) "Did she not examine him?"
past-negative-question = refl , refl

plural-question : RoundTrip (pro theyP does (double-object giveV (pro heP) these-books))
  (question (clause (infl present positive no-modal simple-aspect))) "Do they give him these books?"
plural-question = refl , refl

copula-question : RoundTrip (these-books does (copular oldA))
  (question (clause (infl past positive no-modal simple-aspect))) "Were these books old?"
copula-question = refl , refl

progressive-text : RoundTrip (mary does sleep)
  (statement (clause (infl past positive no-modal progressive))) "Mary was sleeping."
progressive-text = refl , refl

perfect-text : RoundTrip (john does (eat apple))
  (statement (clause (infl present positive no-modal perfect))) "John has eaten the apple."
perfect-text = refl , refl

perfect-progressive-text : RoundTrip reading-example
  (question (clause (infl present positive no-modal perfect-progressive)))
  "Has John been reading this book?"
perfect-progressive-text = refl , refl

modal-negative : RoundTrip reading-example
  (statement (clause (infl present negative (with-modal canM) simple-aspect)))
  "John cannot read this book."
modal-negative = refl , refl

-- Passive uses the existing VP and puts the agent in objective case.
passive-reading : Sentence
passive-reading = this-book does (passive-by readV john)

passive-question : RoundTrip passive-reading
  (question (clause (infl present positive no-modal perfect))) "Has this book been read by John?"
passive-question = refl , refl

passive-roles : ∀ ρ m i (v : Binary) x y →
  interpret ρ (x does (transitive v y)) (utter m (clause i)) ≡
  interpret ρ (y does (passive-by v x)) (utter m (clause i))
passive-roles ρ m i v x y = refl

progressive-passive : RoundTrip (pro heP does (passive-by examineV (pro sheP)))
  (statement (clause (infl present positive no-modal progressive))) "He is being examined by her."
progressive-passive = refl , refl

agentless-passive : RoundTrip (these-books does (passive readV))
  (question (clause (infl present positive (with-modal willM) simple-aspect)))
  "Will these books be read?"
agentless-passive = refl , refl

stacked : Inflection
stacked = infl past negative (with-modal mayM) perfect-progressive

stacked-forms : chain declarative stacked passive-head ≡
  (modal mayM ▹ perfect-have ▹ progressive-be ▹ passive-be ▹ main participle)
stacked-forms = refl

stacked-text : RoundTrip passive-reading (statement (clause stacked))
  "This book might not have been being read by John."
stacked-text = refl , refl

-- Each word belongs to the vocabulary. The dependency or order is wrong.
no-finite-after-do : parse "Does John reads this book?" ≡ analyses []
no-finite-after-do = refl

no-do-with-be : parse "Did these books be old?" ≡ analyses []
no-do-with-be = refl

no-double-auxiliary : parse "Does John can read this book?" ≡ analyses []
no-double-auxiliary = refl

no-finite-after-modal : parse "John can reads this book." ≡ analyses []
no-finite-after-modal = refl

no-past-after-have : parse "John has ate the apple." ≡ analyses []
no-past-after-have = refl

no-bare-after-progressive : parse "Mary was sleep." ≡ analyses []
no-bare-after-progressive = refl

no-past-after-passive : parse "The apple was ate by John." ≡ analyses []
no-past-after-passive = refl

no-nominative-agent : parse "He is being examined by she." ≡ analyses []
no-nominative-agent = refl

no-wrong-order : parse "John is having read this book." ≡ analyses []
no-wrong-order = refl

subject-control-example : Sentence
subject-control-example = john tries-to leave

subject-raising-example : Sentence
subject-raising-example = john seems-to leave

-- Raising is grammatical but outside the current generator.
no-raising-form : ClauseForm subject-raising-example → ⊥
no-raising-form (utter _ (clause _ {{()}}))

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
