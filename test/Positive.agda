{-# OPTIONS --safe #-}
module Positive where

open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.String using (String)
open import English.DSL
open import English.Linearize
open import English.Parse
open import English.Patterns
open import English.Scope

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
plural-mismatch : known-rejection (parse "They examines him.") ≡ true
plural-mismatch = refl

singular-mismatch : known-rejection (parse "She examine him.") ≡ true
singular-mismatch = refl

subject-case-mismatch : known-rejection (parse "Her examines him.") ≡ true
subject-case-mismatch = refl

object-case-mismatch : known-rejection (parse "She examines he.") ≡ true
object-case-mismatch = refl

unknown-verb : parse "She glorps him." ≡ unknown-word "glorps"
unknown-verb = refl

missing-object : known-rejection (parse "She examines.") ≡ true
missing-object = refl

extra-object : known-rejection (parse "She sleeps him.") ≡ true
extra-object = refl

missing-period : known-rejection (parse "She examines him") ≡ true
missing-period = refl

-- Check spelling as well as the complete tree recovered by the parser.
RoundTrip : (s : Sentence) → ClauseForm s → String → Set
RoundTrip s f text = (linearize s f ≡ text) × UniqueRoundTrip s f

TwoReadings : String → Analysis → Analysis → Set
TwoReadings text a b = (parse text ≡ analyses (a ∷ b ∷ [])) ×
  (reproduce a ≡ text) × (reproduce b ≡ text)

singular-book : RoundTrip (this-book does (copular oldA)) present-affirmative
                "This book is old."
singular-book = refl , refl

plural-books : RoundTrip (these-books does (copular oldA)) present-affirmative
               "These books are old."
plural-books = refl , refl

plural-verb : RoundTrip (common theseD (modified oldA) personN does sleep)
              present-affirmative "These old people sleep."
plural-verb = refl , refl

wrong-determiner : known-rejection (parse "These book is old.") ≡ true
wrong-determiner = refl

wrong-agreement : known-rejection (parse "These books is old.") ≡ true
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

wrong-article : known-rejection (parse "Mary eats an red apple.") ≡ true
wrong-article = refl

mass-subject : RoundTrip (common thisD plain waterN does (copular redA))
               present-affirmative "This water is red."
mass-subject = refl , refl

no-mass-plural : Determiner mass plural → ⊥
no-mass-plural (suchD ())
no-mass-plural (noD ())
no-mass-plural (noSuchD ())
no-mass-plural (allThe ())
no-mass-plural (halfThe ())

no-indefinite-water : known-rejection (parse "A water is red.") ≡ true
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

no-double-explain : known-rejection (parse "John explained Mary the problem.") ≡ true
no-double-explain = refl

give-text : RoundTrip (pro sheP does (double-object giveV (pro heP) these-books))
            past-affirmative "She gave him these books."
give-text = refl , refl

no-nominative-recipient : known-rejection (parse "She gave he these books.") ≡ true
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

no-object-complement : known-rejection (parse "John made Mary.") ≡ true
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
no-finite-after-do : known-rejection (parse "Does John reads this book?") ≡ true
no-finite-after-do = refl

no-do-with-be : known-rejection (parse "Did these books be old?") ≡ true
no-do-with-be = refl

no-double-auxiliary : known-rejection (parse "Does John can read this book?") ≡ true
no-double-auxiliary = refl

no-finite-after-modal : known-rejection (parse "John can reads this book.") ≡ true
no-finite-after-modal = refl

no-past-after-have : known-rejection (parse "John has ate the apple.") ≡ true
no-past-after-have = refl

no-bare-after-progressive : known-rejection (parse "Mary was sleep.") ≡ true
no-bare-after-progressive = refl

no-past-after-passive : known-rejection (parse "The apple was ate by John.") ≡ true
no-past-after-passive = refl

no-nominative-agent : known-rejection (parse "He is being examined by she.") ≡ true
no-nominative-agent = refl

no-wrong-order : known-rejection (parse "John is having read this book.") ≡ true
no-wrong-order = refl

subject-control-example : Sentence
subject-control-example = john tries-to leave

subject-raising-example : Sentence
subject-raising-example = john seems-to leave

raising-text : RoundTrip subject-raising-example present-affirmative "John seems to leave."
raising-text = refl , refl

control-text : RoundTrip subject-control-example present-affirmative "John tries to leave."
control-text = refl , refl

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

-- Finite complements have independent subjects and inflections.
present-simple : Inflection
present-simple = infl present positive no-modal simple-aspect

embedded-reading : RoundTrip (mary does (embed-that thinkV reading-clause))
  present-affirmative "Mary thinks that John reads this book."
embedded-reading = refl , refl

embedded-negative : Inflection
embedded-negative = infl past negative no-modal simple-aspect

thought : Sentence
thought = pro sheP does (that-clause thinkV (pro heP) embedded-negative (read-book this-book))

thought-question : RoundTrip thought (question (clause present-simple))
  "Does she think that he did not read this book?"
thought-question = refl , refl

thought-content : ∀ ρ → interpret ρ thought (question (clause present-simple)) ≡
  clause-meaning interrogative present-simple
    (reported thinkV (ρ sheP) embedded-negative (two readV (ρ heP) bookE))
thought-content ρ = refl

embedded-weather : RoundTrip
  (mary does (that-clause sayV it (infl present positive (with-modal willM) simple-aspect) rain))
  past-affirmative "Mary said that it will rain."
embedded-weather = refl , refl

embedded-case : known-rejection (parse "Does she think that him did not read this book?") ≡ true
embedded-case = refl

embedded-inversion : known-rejection (parse "Does she think that did he not read this book?") ≡ true
embedded-inversion = refl

embedded-agreement : known-rejection (parse "Mary thinks that they reads this book.") ≡ true
embedded-agreement = refl

embedded-unknown : parse "Mary thinks that John glorps this book." ≡ unknown-word "glorps"
embedded-unknown = refl

-- Lexical senses select that, to + infinitive, or a gerund.
want-text : RoundTrip (john does (control-s wantV (read-book this-book)))
  present-affirmative "John wants to read this book."
want-text = refl , refl

enjoy-reading : Sentence
enjoy-reading = john does (gerund-clause enjoyV simple-ing (read-book this-book))

enjoy-text : RoundTrip enjoy-reading present-affirmative "John enjoys reading this book."
enjoy-text = refl , refl

enjoy-roles : ∀ ρ → meaning ρ enjoy-reading ≡
  activity enjoyV johnE simple-ing (two readV johnE bookE)
enjoy-roles ρ = refl

enjoy-literal : ∀ ρ → Literal ρ enjoy-reading
enjoy-literal ρ = refl , (refl , refl)

-- The subject understood in the gerund comes from the nearest clause.
reported-activity : Sentence
reported-activity = mary does (that-clause thinkV john present-simple
  (gerund-clause enjoyV simple-ing (read-book this-book)))

reported-text : RoundTrip reported-activity present-affirmative
  "Mary thinks that John enjoys reading this book."
reported-text = refl , refl

reported-roles : ∀ ρ → meaning ρ reported-activity ≡
  reported thinkV maryE present-simple (meaning ρ enjoy-reading)
reported-roles ρ = refl

no-enjoy-infinitive : known-rejection (parse "John enjoys to read this book.") ≡ true
no-enjoy-infinitive = refl

no-enjoy-that : known-rejection (parse "John enjoys that Mary reads this book.") ≡ true
no-enjoy-that = refl

try-reading : RoundTrip (john does (gerund-clause try-ingV simple-ing (read-book this-book)))
  past-affirmative "John tried reading this book."
try-reading = refl , refl

try-to-read : RoundTrip (john tries-to (read-book this-book))
  past-affirmative "John tried to read this book."
try-to-read = refl , refl

-- The nonfinite chain selects its own forms, starting with bare or ing.
perfect-infinitive : RoundTrip (john does (raise-s-with seemV perfect leave))
  present-affirmative "John seems to have left."
perfect-infinitive = refl , refl

perfect-progressive-infinitive : RoundTrip
  (john does (raise-s-with seemV perfect-progressive (read-book this-book)))
  present-affirmative "John seems to have been reading this book."
perfect-progressive-infinitive = refl , refl

perfect-infinitive-meaning : ∀ ρ →
  meaning ρ (john does (raise-s-with seemV perfect leave)) ≡
    sr seemV (aspectual perfect (one leaveV johnE))
perfect-infinitive-meaning ρ = refl

passive-gerund : RoundTrip (pro heP does (gerund-clause enjoyV simple-ing (passive-by examineV mary)))
  present-affirmative "He enjoys being examined by Mary."
passive-gerund = refl , refl

perfect-gerund : RoundTrip (mary does (gerund-clause enjoyV perfect-ing (passive thankV)))
  past-affirmative "Mary enjoyed having been thanked."
perfect-gerund = refl , refl

no-finite-infinitive : known-rejection (parse "John seems to has left.") ≡ true
no-finite-infinitive = refl

no-bare-gerund : known-rejection (parse "John enjoys read this book.") ≡ true
no-bare-gerund = refl

-- Reading can name an activity with no overt object. Examine still needs one.
reading-activity : VP referential closed
reading-activity = unary readActivityV

enjoy-reading-activity : RoundTrip (john does (gerund-clause enjoyV simple-ing reading-activity))
  present-affirmative "John enjoys reading."
enjoy-reading-activity = refl , refl

no-examining : known-rejection (parse "John enjoys examining.") ≡ true
no-examining = refl

-- Only raisers share an expletive requirement. Raised pronouns take object case.
weather-text : RoundTrip weather-example present-affirmative "It seems to rain."
weather-text = refl , refl

existence-text : RoundTrip existence-example present-affirmative "There is likely to be a problem."
existence-text = refl , refl

raised-weather-text : RoundTrip object-weather-example present-affirmative "Mary expects it to rain."
raised-weather-text = refl , refl

raised-existence-text : RoundTrip object-existence-example present-affirmative
  "Mary believes there to be a problem."
raised-existence-text = refl , refl

object-pronoun-text : RoundTrip (mary expects pro heP to leave)
  present-affirmative "Mary expects him to leave."
object-pronoun-text = refl , refl

object-controller-text : RoundTrip (mary persuades pro heP to leave)
  past-affirmative "Mary persuaded him to leave."
object-controller-text = refl , refl

no-raised-nominative : known-rejection (parse "Mary expects he to leave.") ≡ true
no-raised-nominative = refl

no-weather-control : known-rejection (parse "It tries to rain.") ≡ true
no-weather-control = refl

no-object-weather-control : known-rejection (parse "Mary persuades it to rain.") ≡ true
no-object-weather-control = refl

odd-control-text : RoundTrip strange-but-grammatical present-affirmative
  "The color red tries to be his favorite color."
odd-control-text = refl , refl

-- Equivalence to the original readings, including gaps under other predicates.
tough-preserved : ∀ ρ {g} a (e : NonSubject g) x (v : VP referential g) →
  meaning ρ (simple x (be-tough a e v)) ≡ difficulty a (generic-reading ρ e x v)
tough-preserved ρ a e x v rewrite fill-meaning ρ (ref personE) e x v = refl

degree-preserved : ∀ ρ {g} a x (v : VP referential g) →
  meaning ρ (simple x (be-degree a v)) ≡ excessive a (entity ρ x) (degree-reading ρ x v)
degree-preserved ρ {closed} a x v = refl
degree-preserved ρ {direct-object} a x v rewrite fill-meaning ρ (ref personE) direct x v = refl
degree-preserved ρ {prep-object} a x v rewrite fill-meaning ρ (ref personE) prep x v = refl

combined : Sentence
combined = this-book seems-to (be-tough easyA direct read-gap)

combined-text : RoundTrip combined present-affirmative "This book seems to be easy to read."
combined-text = refl , refl

combined-roles : ∀ ρ → meaning ρ combined ≡
  sr seemV (difficulty easyA (two readV personE bookE))
combined-roles ρ = refl

combined-literal : ∀ ρ → Literal ρ combined
combined-literal ρ = refl , refl

combined-question : RoundTrip (these-books seems-to (be-tough easyA direct read-gap))
  (question (clause present-simple)) "Do these books seem to be easy to read?"
combined-question = refl , refl

combined-mismatch : known-rejection (parse "Does these books seem to be easy to read?") ≡ true
combined-mismatch = refl

no-saturated-tough : known-rejection (parse "This book seems to be easy to read it.") ≡ true
no-saturated-tough = refl

nested-text : RoundTrip nested present-affirmative "This book is hard to persuade John to read."
nested-text = refl , refl

tough-preposition-text : RoundTrip tough-preposition present-affirmative
  "The chair is easy to sit on."
tough-preposition-text = refl , refl

passive-preposition-text : RoundTrip tough-passive-preposition present-affirmative
  "The hospital is difficult to be admitted to."
passive-preposition-text = refl , refl

-- A passive with no residual gap is possible under Degree, even under Raising.
raised-degree : Sentence
raised-degree = this-problem seems-to (be-degree difficultG be-mentioned)

raised-degree-text : RoundTrip raised-degree present-affirmative
  "This problem seems to be too difficult to be mentioned."
raised-degree-text = refl , refl

raised-degree-roles : ∀ ρ → meaning ρ raised-degree ≡
  sr seemV (excessive difficultG problemE (two mentionV personE problemE))
raised-degree-roles ρ = refl

-- With both frames of leave the infinitive can also have an object
-- gap. The subject reading still comes first.
degree-subject : linearize (john seems-to (be-degree tiredG leave)) present-affirmative ≡
  "John seems to be too tired to leave."
degree-subject = refl

degree-leave-frames : parse "John seems to be too tired to leave." ≡ analyses
  (analysis (john seems-to (be-degree tiredG leave)) present-affirmative ∷
   analysis (john seems-to (be-degree tiredG (object-gap leavePlaceV))) present-affirmative ∷ [])
degree-leave-frames = refl

degree-subject-only : RoundTrip (john seems-to (be-degree tiredG (transitive leavePlaceV (ref officeE))))
  present-affirmative "John seems to be too tired to leave the office."
degree-subject-only = refl , refl

degree-object : TwoReadings "This book seems to be too difficult to read."
  (analysis (this-book seems-to (be-degree difficultG reading-activity)) present-affirmative)
  (analysis (this-book seems-to (be-degree difficultG read-gap)) present-affirmative)
degree-object = refl , (refl , refl)

no-tough-passive : known-rejection (parse "This problem seems to be difficult to be mentioned.") ≡ true
no-tough-passive = refl

no-tough-passive-in-class : known-rejection (parse "This problem is difficult to be mentioned in this class.") ≡ true
no-tough-passive-in-class = refl

-- Both the matrix predicate and its infinitive can host the modifier.
degree-modifier-text : linearize degree-passive present-affirmative ≡
  "This problem is too difficult to be mentioned in this class."
degree-modifier-text = refl

degree-attachments : parse "This problem is too difficult to be mentioned in this class." ≡
  analyses (analysis (this-problem does (in-class (be-degree difficultG be-mentioned)))
              present-affirmative ∷ analysis degree-passive present-affirmative ∷ [])
degree-attachments = refl

-- Lexical selection is checked after parsing, including in a nested VP.
odd-embedded : Sentence
odd-embedded = mary does (that-clause thinkV this-book present-simple (raise-s seemV sleep))

odd-embedded-text : RoundTrip odd-embedded present-affirmative
  "Mary thinks that this book seems to sleep."
odd-embedded-text = refl , refl

no-embedded-sleeper : ∀ ρ → Literal ρ odd-embedded → ⊥
no-embedded-sleeper ρ (_ , ())

-- One unsaturated clause serves both a wh question and a relative.
past-simple : Inflection
past-simple = infl past positive no-modal simple-aspect

which-book : WhPhrase
which-book = which singular plain bookN

mary-read : Dependency
mary-read = object-site direct mary read-gap

book-question : Sentence
book-question = wh which-book mary-read

book-relative : NP referential
book-relative = relative theD plain bookN past-simple mary-read

book-question-text : RoundTrip book-question (ask past-simple) "Which book did Mary read?"
book-question-text = refl , refl

question-roles : ∀ ρ → interpret ρ book-question (ask past-simple) ≡
  clause-meaning interrogative past-simple (queried which-book (two readV maryE bookE))
question-roles ρ = refl

relative-text : np-form nominative book-relative ≡ "the book that Mary read"
relative-text = refl

relative-parse : parse-np "the book that Mary read" ≡ book-relative ∷ []
relative-parse = refl

-- The relative retains both inflections of homographic "read".
relative-ambiguity : parse-np "the book that I read" ≡
  relative theD plain bookN present-simple (object-site direct (pro iP) read-gap) ∷
  relative theD plain bookN past-simple (object-site direct (pro iP) read-gap) ∷ []
relative-ambiguity = refl

relative-subject : RoundTrip (book-relative does (copular oldA))
  present-affirmative "The book that Mary read is old."
relative-subject = refl , refl

relative-object : RoundTrip (john does (read-book book-relative))
  present-affirmative "John reads the book that Mary read."
relative-object = refl , refl

relative-roles : ∀ ρ → meaning ρ (john does (read-book book-relative)) ≡
  restricted bookE past-simple (two readV maryE bookE) (two readV johnE bookE)
relative-roles ρ = refl

relative-literal : ∀ ρ → Literal ρ (john does (read-book book-relative))
relative-literal ρ = (refl , refl) , (refl , refl)

-- A resumptive object would close the VP too soon. A relative never inverts.
no-resumptive-question : known-rejection (parse "Which book did Mary read it?") ≡ true
no-resumptive-question = refl

no-resumptive-relative : parse-np "the book that Mary read it" ≡ []
no-resumptive-relative = refl

no-inverted-relative : parse-np "the book that did Mary read" ≡ []
no-inverted-relative = refl

no-missing-inversion : known-rejection (parse "Which book Mary read?") ≡ true
no-missing-inversion = refl

no-inflected-after-did : known-rejection (parse "Which book did Mary reads?") ≡ true
no-inflected-after-did = refl

no-medial-capital : known-rejection (parse "Which book Did Mary read?") ≡ true
no-medial-capital = refl

-- The subject supplies agreement directly. Objects keep their ordinary case.
who-reads : Sentence
who-reads = wh who (subject-site (read-book this-book))

who-reads-text : RoundTrip who-reads (ask present-simple) "Who reads this book?"
who-reads-text = refl , refl

who-reads-roles : ∀ ρ → meaning ρ who-reads ≡ queried who (two readV personE bookE)
who-reads-roles ρ = refl

plural-wh : RoundTrip (wh (which plural plain personN) (subject-site (examine (pro heP))))
  (ask present-simple) "Which people examine him?"
plural-wh = refl , refl

wrong-wh-number : known-rejection (parse "Which people examines him?") ≡ true
wrong-wh-number = refl

wrong-wh-case : known-rejection (parse "Which people examine he?") ≡ true
wrong-wh-case = refl

wh-subject-negative : RoundTrip who-reads (ask (infl present negative no-modal simple-aspect))
  "Who does not read this book?"
wh-subject-negative = refl , refl

wh-object-perfect : RoundTrip (wh which-book (object-site direct (pro sheP) read-gap))
  (ask (infl present positive no-modal perfect)) "Which book has she read?"
wh-object-perfect = refl , refl

wh-object-subject-case : known-rejection (parse "Which book did her read?") ≡ true
wh-object-subject-case = refl

-- "her" cannot be the subject of perfect have. With causative have,
-- "her" can be the reader (bare infinitive) or the patient (participle).
odd-reader-question : Sentence
odd-reader-question = wh which-book (subject-site (event-object haveEvent (pro sheP) whole reading-activity))

odd-causative-question : Sentence
odd-causative-question = wh which-book
  (subject-site (result-object haveEvent refl (pro sheP) readV implicit-agent))

only-causative : TwoReadings "Which book has her read?"
  (analysis odd-reader-question (ask present-simple))
  (analysis odd-causative-question (ask present-simple))
only-causative = refl , (refl , refl)

no-book-initiator : ∀ ρ → Literal ρ odd-causative-question → ⊥
no-book-initiator ρ (() , _)

no-book-initiator-active : ∀ ρ → Literal ρ odd-reader-question → ⊥
no-book-initiator-active ρ (() , _)

plural-relative : NP referential
plural-relative = relative thePluralD plain personN present-simple (subject-site (examine john))

plural-relative-text : RoundTrip (plural-relative does sleep)
  present-affirmative "The people that examine John sleep."
plural-relative-text = refl , refl

bad-inner-number : known-rejection (parse "The people that examines John sleep.") ≡ true
bad-inner-number = refl

bad-outer-number : known-rejection (parse "The people that examine John sleeps.") ≡ true
bad-outer-number = refl

-- A stranded preposition selects the filler just as a direct object does.
mary-sat-on : Dependency
mary-sat-on = object-site prep mary sit-on-gap

chair-question : Sentence
chair-question = wh (which singular plain chairN) mary-sat-on

chair-question-text : RoundTrip chair-question (ask past-simple) "Which chair did Mary sit on?"
chair-question-text = refl , refl

who-prep : RoundTrip (wh who (object-site prep (pro sheP) talk-to-gap))
  (ask past-simple) "Who did she talk to?"
who-prep = refl , refl

chair-relative : parse-np "the chair that Mary sat on" ≡
  relative theD plain chairN past-simple mary-sat-on ∷ []
chair-relative = refl

chair-roles : ∀ ρ → meaning ρ chair-question ≡
  queried (which singular plain chairN) (pp sitOnV maryE chairE)
chair-roles ρ = refl

missing-preposition : known-rejection (parse "Which chair did Mary sit?") ≡ true
missing-preposition = refl

double-prep-object : known-rejection (parse "Which chair did Mary sit on it?") ≡ true
double-prep-object = refl

-- Dependency interpretation agrees with explicit saturation for all frames.
object-site-meaning : ∀ ρ {k g} (e : NonSubject g) x (y : NP k) (v : VP k g) →
  body ρ (denote ρ x) (object-site e y v) ≡ meaning ρ (simple y (fill-gap e x v))
object-site-meaning ρ e x y v = fill-meaning ρ y e x v

reported-reading : Dependency
reported-reading = object-site direct john (that-clause sayV mary past-simple read-gap)

long-question : RoundTrip (wh which-book reported-reading) (ask past-simple)
  "Which book did John say that Mary read?"
long-question = refl , refl

long-relative : RoundTrip
  (relative theD plain bookN past-simple reported-reading does (copular oldA))
  present-affirmative "The book that John said that Mary read is old."
long-relative = refl , refl

long-roles : ∀ ρ → meaning ρ (wh which-book reported-reading) ≡
  queried which-book (reported sayV johnE past-simple (two readV maryE bookE))
long-roles ρ = refl

no-lower-inversion : known-rejection (parse "Which book did John say that did Mary read?") ≡ true
no-lower-inversion = refl

long-control : RoundTrip
  (wh which-book (object-site direct mary (persuade john to read-gap)))
  (ask past-simple) "Which book did Mary persuade John to read?"
long-control = refl , refl

long-control-roles : ∀ ρ →
  meaning ρ (wh which-book (object-site direct mary (persuade john to read-gap))) ≡
  queried which-book (oc persuadeV maryE johnE (two readV johnE bookE))
long-control-roles ρ = refl

long-gerund : RoundTrip
  (wh which-book (object-site direct mary (gerund-clause enjoyV simple-ing read-gap)))
  (ask past-simple) "Which book did Mary enjoy reading?"
long-gerund = refl , refl

-- A relative binds a local dependency. It cannot pass another one to the matrix.
examiner : NP referential
examiner = relative theD plain personN past-simple (subject-site (examine this-book))

island-baseline : RoundTrip (john does (thank examiner)) past-affirmative
  "John thanked the person that examined this book."
island-baseline = refl , refl

outside-island : RoundTrip (wh which-book (object-site direct (common theD plain personN)
  (object-gap examineV))) (ask past-simple) "Which book did the person examine?"
outside-island = refl , refl

no-relative-escape : known-rejection (parse "Which book did John thank the person that examined?") ≡ true
no-relative-escape = refl

-- The relative can contain another, independently bound relative.
nested-relative : RoundTrip
  (relative theD plain personN past-simple (subject-site (read-book book-relative)) does sleep)
  present-affirmative "The person that read the book that Mary read sleeps."
nested-relative = refl , refl

-- Selection failures remain visible inside questions and relative clauses.
odd-wh : Sentence
odd-wh = wh which-book (subject-site sleep)

odd-wh-text : RoundTrip odd-wh (ask present-simple) "Which book sleeps?"
odd-wh-text = refl , refl

no-literal-wh : ∀ ρ → Literal ρ odd-wh → ⊥
no-literal-wh ρ ()

odd-relative : Sentence
odd-relative = relative theD plain bookN present-simple (subject-site sleep) does (copular oldA)

odd-relative-text : RoundTrip odd-relative present-affirmative "The book that sleeps is old."
odd-relative-text = refl , refl

no-literal-relative : ∀ ρ → Literal ρ odd-relative → ⊥
no-literal-relative ρ (() , _)

-- The same PP may describe the seeing event or modify its object.
a-man a-telescope man-with-telescope : NP referential
a-man = common aD plain manN
a-telescope = common aD plain telescopeN
man-with-telescope = with-noun aD plain manN a-telescope

tool-reading owner-reading : Sentence
tool-reading = pro iP does (with-instrument (transitive seeV a-man) a-telescope)
owner-reading = pro iP does (transitive seeV man-with-telescope)

tool-text : linearize tool-reading past-affirmative ≡ "I saw a man with a telescope."
tool-text = refl

owner-text : linearize owner-reading past-affirmative ≡ linearize tool-reading past-affirmative
owner-text = refl

pp-ambiguity : parse "I saw a man with a telescope." ≡ analyses
  (analysis tool-reading past-affirmative ∷ analysis owner-reading past-affirmative ∷ [])
pp-ambiguity = refl

tool-roles : ∀ ρ → meaning ρ tool-reading ≡ instrument telescopeE (two seeV (ρ iP) manE)
tool-roles ρ = refl

owner-roles : ∀ ρ → meaning ρ owner-reading ≡ possession manE telescopeE (two seeV (ρ iP) manE)
owner-roles ρ = refl

distinct-attachments : ∀ ρ → meaning ρ tool-reading ≡ meaning ρ owner-reading → ⊥
distinct-attachments ρ ()

tool-literal : Literal (λ _ → johnE) tool-reading
tool-literal = refl , (refl , refl)

owner-literal : Literal (λ _ → johnE) owner-reading
owner-literal = refl , (refl , (refl , refl))

-- Neither attachment depends on those individual lexemes.
another-attachment : parse "Mary examined the man with the computer." ≡ analyses
  (analysis (mary does (with-instrument (examine (common theD plain manN)) computer))
            past-affirmative ∷
   analysis (mary does (examine (with-noun theD plain manN computer))) past-affirmative ∷ [])
another-attachment = refl

with-phrase : parse-np "a man with a telescope" ≡ man-with-telescope ∷ []
with-phrase = refl

modifier-agreement : RoundTrip
  (with-noun aD plain manN these-books does sleep) present-affirmative
  "A man with these books sleeps."
modifier-agreement = refl , refl

no-modifier-agreement : known-rejection (parse "A man with these books sleep.") ≡ true
no-modifier-agreement = refl

prepositional-case : parse-np "the men with her" ≡ with-noun thePluralD plain manN (pro sheP) ∷ []
prepositional-case = refl

bad-prepositional-case : parse-np "the men with she" ≡ []
bad-prepositional-case = refl

-- A syntactically available tool need not be a physical object.
odd-instrument : Sentence
odd-instrument = john does (with-instrument (examine mary) this-problem)

odd-instrument-text : RoundTrip odd-instrument present-affirmative
  "John examines Mary with this problem."
odd-instrument-text = refl , refl

no-abstract-tool : ∀ ρ → Literal ρ odd-instrument → ⊥
no-abstract-tool ρ (() , _)

-- VP modifiers go after complements. They preserve gaps and auxiliary selection.
careful-reading : RoundTrip (john does (manner (read-book this-book) carefullyAdv))
  present-affirmative "John reads this book carefully."
careful-reading = refl , refl

no-split-object : known-rejection (parse "John reads carefully this book.") ≡ true
no-split-object = refl

no-adjective-for-adverb : known-rejection (parse "John reads this book careful.") ≡ true
no-adjective-for-adverb = refl

modified-passive : RoundTrip (this-book does (manner (passive readV) slowlyAdv))
  (question (clause (infl present positive no-modal progressive)))
  "Is this book being read slowly?"
modified-passive = refl , refl

modified-gap : Sentence
modified-gap = wh (which singular plain manN) (object-site direct mary
  (with-instrument (manner (object-gap examineV) carefullyAdv) a-telescope))

modified-gap-text : RoundTrip modified-gap (ask past-simple)
  "Which man did Mary examine carefully with a telescope?"
modified-gap-text = refl , refl

modified-gap-roles : ∀ ρ → meaning ρ modified-gap ≡
  queried (which singular plain manN) (instrument telescopeE (manner-of carefullyAdv (two examineV maryE manE)))
modified-gap-roles ρ = refl

-- The adjective determines the comparative form. Both arguments
-- must satisfy its selectional restriction for a literal reading.
older : RoundTrip (john does (compare-to greater oldA mary))
  present-affirmative "John is older than Mary."
older = refl , refl

happier : RoundTrip (mary does (compare-to greater happyA (pro heP)))
  (question (clause present-simple)) "Is Mary happier than him?"
happier = refl , refl

more-careful : RoundTrip (pro theyP does (compare-to greater carefulA (pro sheP)))
  past-affirmative "They were more careful than her."
more-careful = refl , refl

as-old : RoundTrip (john does (compare-to equal-degree oldA mary))
  present-affirmative "John is as old as Mary."
as-old = refl , refl

comparison-roles : ∀ ρ → meaning ρ (john does (compare-to greater oldA mary)) ≡
  comparison greater oldA johnE maryE
comparison-roles ρ = refl

wrong-marker : known-rejection (parse "John is older as Mary.") ≡ true
wrong-marker = refl

wrong-equative : known-rejection (parse "John is as old than Mary.") ≡ true
wrong-equative = refl

double-comparative : known-rejection (parse "John is more older than Mary.") ≡ true
double-comparative = refl

odd-comparison : RoundTrip (mary does (compare-to greater happyA this-book))
  present-affirmative "Mary is happier than this book."
odd-comparison = refl , refl

no-happy-standard : ∀ ρ → Literal ρ (mary does (compare-to greater happyA this-book)) → ⊥
no-happy-standard ρ (_ , ())

-- A subordinate clause has its own finite chain and may precede the main clause.
will-present : Inflection
will-present = infl present positive (with-modal willM) simple-aspect

rain-condition : Sentence
rain-condition = linked mary leave (subordinate ifC) it present-simple rain

final-condition : RoundTrip rain-condition (connect will-present)
  "Mary will leave if it rains."
final-condition = refl , refl

initial-condition : RoundTrip rain-condition (fronted will-present)
  "If it rains, Mary will leave."
initial-condition = refl , refl

conditional-roles : ∀ ρ → interpret ρ rain-condition (fronted will-present) ≡
  clause-meaning declarative will-present
    (connection (subordinate ifC) (one leaveV maryE) present-simple raining)
conditional-roles ρ = refl

same-subordination : ∀ ρ {k l} (x : NP k) v c (y : NP l) j w i →
  let s = linked x v (subordinate c) y j w in
  interpret ρ s (fronted i) ≡ interpret ρ s (connect i)
same-subordination ρ x v c y j w i = refl

reason-text : RoundTrip (linked (pro heP) leave (subordinate becauseC) (pro sheP)
  (infl past negative no-modal simple-aspect) arrive)
  (connect past-simple) "He left because she did not arrive."
reason-text = refl , refl

temporal-text : RoundTrip (linked (pro theyP) (manner leave quicklyAdv)
  (subordinate whenC) john past-simple arrive)
  (fronted past-simple) "When John arrived, they left quickly."
temporal-text = refl , refl

bad-condition-agreement : known-rejection (parse "If it rain, Mary will leave.") ≡ true
bad-condition-agreement = refl

no-conditional-inversion : known-rejection (parse "If does it rain, Mary will leave.") ≡ true
no-conditional-inversion = refl

no-dangling-because : known-rejection (parse "He left because.") ≡ true
no-dangling-because = refl

-- Full clauses have independent subjects. Under subject sharing, both
-- simple finite verbs must agree with the same overt NP.
two-clauses : RoundTrip (linked john leave (coordinate butC) (pro theyP)
  (infl past negative no-modal simple-aspect) leave)
  (connect past-simple) "John left but they did not leave."
two-clauses = refl , refl

shared-example : Sentence
shared-example = linked john (read-book this-book) (coordinate andC) john present-simple sleep

shared-text : RoundTrip shared-example (share-subject present)
  "John reads this book and sleeps."
shared-text = refl , refl

repeated-subject : RoundTrip shared-example (connect present-simple)
  "John reads this book and John sleeps."
repeated-subject = refl , refl

disjunctive-text : RoundTrip
  (linked (pro theyP) arrive (coordinate orC) (pro theyP) present-simple leave)
  (share-subject present) "They arrive or leave."
disjunctive-text = refl , refl

no-second-agreement : known-rejection (parse "John reads this book and sleep.") ≡ true
no-second-agreement = refl

no-second-case : known-rejection (parse "John sleeps and her sleeps.") ≡ true
no-second-case = refl

-- In parallel VP ellipsis, the second subject supplies agreement and
-- the first predicate supplies the missing material.
parallel-reading : Sentence
parallel-reading = linked john (read-book this-book) (coordinate andC)
  (pro theyP) present-simple (read-book this-book)

parallel-text : RoundTrip parallel-reading (elide-vp present no-modal simple-aspect)
  "John reads this book and they do too."
parallel-text = refl , refl

parallel-roles : ∀ ρ → meaning ρ parallel-reading ≡ connection (coordinate andC)
  (two readV johnE bookE) present-simple (two readV (ρ theyP) bookE)
parallel-roles ρ = refl

ellipsis-preserves-meaning : ∀ ρ {k} (x y : NP k) v t m a →
  let i = infl t positive m a
      s = linked x v (coordinate andC) y i v
  in interpret ρ s (elide-vp t m a) ≡ interpret ρ s (connect i)
ellipsis-preserves-meaning ρ x y v t m a = refl

ellipsis-copula : RoundTrip
  (linked (pro iP) (copular happyA) (coordinate andC) mary present-simple (copular happyA))
  (elide-vp present no-modal simple-aspect) "I am happy and Mary is too."
ellipsis-copula = refl , refl

ellipsis-perfect : RoundTrip
  (linked (pro theyP) leave (coordinate andC) mary (infl present positive no-modal perfect) leave)
  (elide-vp present no-modal perfect) "They have left and Mary has too."
ellipsis-perfect = refl , refl

ellipsis-modal : RoundTrip
  (linked john (manner leave quicklyAdv) (coordinate andC) mary will-present (manner leave quicklyAdv))
  (elide-vp present (with-modal willM) simple-aspect) "John will leave quickly and Mary will too."
ellipsis-modal = refl , refl

bad-ellipsis-agreement : known-rejection (parse "John reads this book and they does too.") ≡ true
bad-ellipsis-agreement = refl

wrong-auxiliary : known-rejection (parse "I am happy and Mary does too.") ≡ true
wrong-auxiliary = refl

no-antecedent : known-rejection (parse "Mary does too.") ≡ true
no-antecedent = refl

odd-ellipsis : Sentence
odd-ellipsis = linked john sleep (coordinate andC) this-book present-simple sleep

odd-ellipsis-text : RoundTrip odd-ellipsis (elide-vp present no-modal simple-aspect)
  "John sleeps and this book does too."
odd-ellipsis-text = refl , refl

no-ellipsis-sleeper : ∀ ρ → Literal ρ odd-ellipsis → ⊥
no-ellipsis-sleeper ρ (_ , ())

-- One past-tense parse, two scope readings. The present has "reads".
every-student a-book every-book : NP referential
every-student = common everyD plain studentN
a-book = common aD plain bookN
every-book = common everyD plain bookN

students-read : Sentence
students-read = every-student does (read-book a-book)

quantified-past : RoundTrip students-read past-affirmative "Every student read a book."
quantified-past = refl , refl

quantified-present : RoundTrip students-read present-affirmative "Every student reads a book."
quantified-present = refl , refl

no-every-plural : known-rejection (parse "Every students read a book.") ≡ true
no-every-plural = refl

no-every-mass : known-rejection (parse "Every water is red.") ≡ true
no-every-mass = refl

no-every-agreement : known-rejection (parse "Every student have read a book.") ≡ true
no-every-agreement = refl

quantified-literal : ∀ ρ → Literal ρ students-read
quantified-literal ρ = refl , refl

odd-quantified : RoundTrip (every-book does sleep) present-affirmative "Every book sleeps."
odd-quantified = refl , refl

no-sleeping-books : ∀ ρ → Literal ρ (every-book does sleep) → ⊥
no-sleeping-books ρ ()

no-free-index : Index 0 → ⊥
no-free-index ()

per-student shared-book : Formula 0
per-student = tensed past (quantify (every plain studentN)
  (quantify (some plain bookN) (pred₂ readV (bound (up here)) (bound here))))
shared-book = tensed past (quantify (some plain bookN)
  (quantify (every plain studentN) (pred₂ readV (bound here) (bound (up here)))))

book-readings : ∀ ρ → scope-of ρ (analysis students-read past-affirmative) ≡
  readings (per-student ∷ shared-book ∷ [])
book-readings ρ = refl

passive-scopes : ∀ ρ → scope ρ (a-book does (passive-by readV every-student)) past-affirmative ≡
  readings (shared-book ∷ per-student ∷ [])
passive-scopes ρ = refl

passive-quantifiers : RoundTrip (a-book does (passive-by readV every-student))
  past-affirmative "A book was read by every student."
passive-quantifiers = refl , refl

-- The construction generalizes to other predicates and restrictors.
two-quantifiers : ∀ ρ v m n a b →
  scope ρ (common everyD m n does (transitive v (common aD a b))) present-affirmative ≡
  readings
   (tensed present (quantify (every m n)
     (quantify (some a b) (pred₂ v (bound (up here)) (bound here)))) ∷
    tensed present (quantify (some a b)
     (quantify (every m n) (pred₂ v (bound here) (bound (up here))))) ∷ [])
two-quantifiers ρ v m n a b = refl

adjacent-universals : ∀ ρ → scope ρ (every-student does (read-book every-book)) past-affirmative ≡
  readings (tensed past (quantify (every plain studentN)
    (quantify (every plain bookN) (pred₂ readV (bound (up here)) (bound here)))) ∷ [])
adjacent-universals ρ = refl

-- Each student takes the same argument position regardless of scope.
none-left not-all-left each-can all-can : Formula 0
none-left = tensed past (quantify (every plain studentN) (neg (pred₁ leaveV (bound here))))
not-all-left = tensed past (neg (quantify (every plain studentN) (pred₁ leaveV (bound here))))
each-can = tensed present (quantify (every plain studentN) (modalized canM (pred₁ leaveV (bound here))))
all-can = tensed present (modalized canM (quantify (every plain studentN) (pred₁ leaveV (bound here))))

negative-quantifier : RoundTrip (every-student does leave) (statement (clause embedded-negative))
  "Every student did not leave."
negative-quantifier = refl , refl

negative-scopes : ∀ ρ → scope ρ (every-student does leave) (statement (clause embedded-negative)) ≡
  readings (none-left ∷ not-all-left ∷ [])
negative-scopes ρ = refl

negative-object : ∀ ρ → scope ρ (john does (read-book a-book)) (statement (clause embedded-negative)) ≡
  readings (tensed past (quantify (some plain bookN) (neg (pred₂ readV (constant johnE) (bound here)))) ∷
            tensed past (neg (quantify (some plain bookN) (pred₂ readV (constant johnE) (bound here)))) ∷ [])
negative-object ρ = refl

modal-quantifier : RoundTrip (every-student does leave)
  (statement (clause (infl present positive (with-modal canM) simple-aspect)))
  "Every student can leave."
modal-quantifier = refl , refl

modal-scopes : ∀ ρ → scope ρ (every-student does leave)
  (statement (clause (infl present positive (with-modal canM) simple-aspect))) ≡
  readings (each-can ∷ all-can ∷ [])
modal-scopes ρ = refl

cannot-have-left : ∀ ρ → scope ρ (john does leave)
  (statement (clause (infl present negative (with-modal canM) perfect))) ≡
  readings (tensed present (neg (modalized canM (aspectualized perfect (pred₁ leaveV (constant johnE))))) ∷ [])
cannot-have-left ρ = refl

no-silent-loss : ∀ ρ → scope ρ (john does (transitive seeV man-with-telescope)) present-affirmative ≡
  outside-fragment
no-silent-loss ρ = refl

-- Local reflexives share the subject's term. Ordinary pronouns consult ρ.
self-exam : VP referential closed
self-exam = reflexive examineV

bound-text : RoundTrip (every-student does self-exam) present-affirmative
  "Every student examines themselves."
bound-text = refl , refl

bound-once : ∀ ρ v m n → scope ρ (common everyD m n does (reflexive v)) present-affirmative ≡
  readings (tensed present (quantify (every m n) (pred₂ v (bound here) (bound here))) ∷ [])
bound-once ρ v m n = refl

contextual-object : ∀ ρ → scope ρ (every-student does (examine (pro heP))) present-affirmative ≡
  readings (tensed present (quantify (every plain studentN)
    (pred₂ examineV (bound here) (constant (ρ heP)))) ∷ [])
contextual-object ρ = refl

local-text : RoundTrip (john does self-exam) present-affirmative "John examines himself."
local-text = refl , refl

wrong-self : known-rejection (parse "John examines herself.") ≡ true
wrong-self = refl

no-free-self : known-rejection (parse "Himself examines John.") ≡ true
no-free-self = refl

you-singular-self : RoundTrip (pro youSgP does self-exam) present-affirmative "You examine yourself."
you-singular-self = refl , refl

you-plural-self : RoundTrip (pro youPlP does self-exam) present-affirmative "You examine yourselves."
you-plural-self = refl , refl

subject-raising-self : RoundTrip (pro iP seems-to self-exam) present-affirmative
  "I seem to examine myself."
subject-raising-self = refl , refl

wh-self : RoundTrip (wh (which plural plain studentN) (subject-site self-exam))
  (ask present-simple) "Which students examine themselves?"
wh-self = refl , refl

no-resumptive-self : known-rejection (parse "Which student does Mary examine herself?") ≡ true
no-resumptive-self = refl

object-control-self : RoundTrip (john persuades mary to self-exam) present-affirmative
  "John persuades Mary to examine herself."
object-control-self = refl , refl

control-binder : ∀ ρ → meaning ρ (john persuades mary to self-exam) ≡
  oc persuadeV johnE maryE (two examineV maryE maryE)
control-binder ρ = refl

no-matrix-binder : known-rejection (parse "John persuades Mary to examine himself.") ≡ true
no-matrix-binder = refl

embedded-self : RoundTrip (john does (that-clause thinkV mary present-simple self-exam))
  present-affirmative "John thinks that Mary examines herself."
embedded-self = refl , refl

no-distant-self : known-rejection (parse "John thinks that Mary examines himself.") ≡ true
no-distant-self = refl

elided-self : Sentence
elided-self = linked john self-exam (coordinate andC) mary present-simple self-exam

elided-self-text : RoundTrip elided-self (elide-vp present no-modal simple-aspect)
  "John examines himself and Mary does too."
elided-self-text = refl , refl

elided-self-roles : ∀ ρ → meaning ρ elided-self ≡ connection (coordinate andC)
  (two examineV johnE johnE) present-simple (two examineV maryE maryE)
elided-self-roles ρ = refl

-- Two students, two books. They read either different books or the same
-- book in the past. In each situation only one student leaves.
module Classroom where
  data Individual : Set where
    pupil₁ pupil₂ book₁ book₂ : Individual

  data Situation : Set where
    separate together : Situation

  Point = Tense × Situation

  is-noun : Noun count → Point → Individual → Bool
  is-noun studentN _ pupil₁ = true
  is-noun studentN _ pupil₂ = true
  is-noun bookN _ book₁ = true
  is-noun bookN _ book₂ = true
  is-noun _ _ _ = false

  describes : Adjective → Point → Individual → Bool
  describes oldA _ book₂ = true
  describes _ _ _ = false

  action : Unary → Point → Individual → Bool
  action leaveV (_ , separate) pupil₁ = true
  action leaveV (_ , together) pupil₂ = true
  action _ _ _ = false

  relates : Binary → Point → Individual → Individual → Bool
  relates readV (past , _) pupil₁ book₁ = true
  relates readV (past , separate) pupil₂ book₂ = true
  relates readV (past , together) pupil₂ book₁ = true
  relates _ _ _ _ = false

  possible : Modal → (Point → Bool) → Point → Bool
  possible canM p (t , _) with p (t , separate)
  ... | true = true
  ... | false = p (t , together)
  possible _ p w = p w

  classroom-model : Model Individual Point
  classroom-model = record
    { domain = pupil₁ ∷ pupil₂ ∷ book₁ ∷ book₂ ∷ []
    ; individual = λ { maryE → pupil₂ ; bookE → book₁ ; _ → pupil₁ }
    ; noun = is-noun
    ; adjective = describes
    ; intransitive = action
    ; relation = relates
    ; time = λ t p w → p (t , _×_.snd w)
    ; mode = possible
    ; viewpoint = λ _ p → p
    }

  holds : Formula 0 → Situation → Bool
  holds p s = true-in classroom-model p (present , s)

  different-books : (holds per-student separate ≡ true) × (holds shared-book separate ≡ false)
  different-books = refl , refl

  same-book : (holds per-student together ≡ true) × (holds shared-book together ≡ true)
  same-book = refl , refl

  no-reading-now : holds (tensed present (quantify (every plain studentN)
    (quantify (some plain bookN) (pred₂ readV (bound (up here)) (bound here))))) together ≡ false
  no-reading-now = refl

  -- Only the second book is old. Neither situation supplies it to both.
  adjective-restriction : ∀ s → holds (tensed past (quantify (every plain studentN)
    (quantify (some (modified oldA) bookN) (pred₂ readV (bound (up here)) (bound here))))) s ≡ false
  adjective-restriction s = refl

  negation-matters : (holds none-left separate ≡ false) × (holds not-all-left separate ≡ true)
  negation-matters = refl , refl

  modality-matters : (holds each-can separate ≡ true) × (holds all-can separate ≡ false)
  modality-matters = refl , refl

-- A matrix question inverts only its own finite auxiliary. The same
-- object dependency also occurs in the direct question book-question.
knows-which : Sentence
knows-which = john does (wh-clause knowV which-book past-simple mary-read)

embedded-wh-text : RoundTrip knows-which present-affirmative
  "John knows which book Mary read."
embedded-wh-text = refl , refl

matrix-inversion : RoundTrip knows-which (question (clause present-simple))
  "Does John know which book Mary read?"
matrix-inversion = refl , refl

no-indirect-inversion : known-rejection (parse "John knows which book did Mary read.") ≡ true
no-indirect-inversion = refl

no-double-inversion : known-rejection (parse "Does John know which book did Mary read?") ≡ true
no-double-inversion = refl

no-indirect-resumption : known-rejection (parse "John knows which book Mary read it.") ≡ true
no-indirect-resumption = refl

embedded-wh-roles : ∀ ρ → interpret ρ knows-which (question (clause present-simple)) ≡
  clause-meaning interrogative present-simple
    (inquiry knowV johnE past-simple (queried which-book (two readV maryE bookE)))
embedded-wh-roles ρ = refl

-- The lower question retains its content under any selecting predicate.
same-wh-content : ∀ ρ x c i b →
  meaning ρ (x does wh-complement c i b) ≡
  add-modifiers (denote ρ x) (inquiry c (entity ρ x) i
    (ClauseMeaning.proposition (interpret ρ (wh-query b) (ask i))))
same-wh-content ρ x c i b = refl

embedded-wh-literal : ∀ ρ → Literal ρ knows-which
embedded-wh-literal ρ = refl , (refl , refl)

-- Both interrogative markers introduce a complete yes/no question.
will-come : Clause (pro heP does come)
will-come = clause will-present

wonder-coming : PolarMarker → Sentence
wonder-coming m = pro iP does (embed-polar wonderV m will-come)

whether-text : RoundTrip (wonder-coming whether) present-affirmative
  "I wonder whether he will come."
whether-text = refl , refl

if-text : RoundTrip (wonder-coming ifQ) present-affirmative
  "I wonder if he will come."
if-text = refl , refl

whether-roles : ∀ ρ → meaning ρ (wonder-coming whether) ≡
  inquiry wonderV (ρ iP) will-present (one comeV (ρ heP))
whether-roles ρ = refl

same-polar-content : ∀ ρ c x {k} (y : NP k) i v →
  meaning ρ (x does (polar-clause c whether y i v)) ≡
  meaning ρ (x does (polar-clause c ifQ y i v))
same-polar-content ρ c x y i v = refl

no-inverted-whether : known-rejection (parse "I wonder whether will he come.") ≡ true
no-inverted-whether = refl

no-inverted-if : known-rejection (parse "I wonder if will he come.") ≡ true
no-inverted-if = refl

no-bare-polar : known-rejection (parse "I wonder he will come.") ≡ true
no-bare-polar = refl

no-open-polar : known-rejection (parse "Which book does John wonder whether Mary read?") ≡ true
no-open-polar = refl

no-second-binding : known-rejection (parse "Which book does John know what Mary read?") ≡ true
no-second-binding = refl

-- Know has both frames. The registered senses of wonder and think each
-- select only one of the two types of finite complement.
know-polar : RoundTrip (john does (polar-clause knowV whether mary past-simple leave))
  present-affirmative "John knows whether Mary left."
know-polar = refl , refl

know-declarative : RoundTrip (john does (that-clause know-thatV mary past-simple leave))
  present-affirmative "John knows that Mary left."
know-declarative = refl , refl

-- The main question asks for a book. Compare matrix-inversion, where
-- the main question asks whether John knows the answer.
which-known-book : Sentence
which-known-book = wh which-book (object-site direct john (that-clause know-thatV mary past-simple read-gap))

known-book-text : RoundTrip which-known-book (ask present-simple)
  "Which book does John know that Mary read?"
known-book-text = refl , refl

known-book-roles : ∀ ρ → meaning ρ which-known-book ≡
  queried which-book (reported know-thatV johnE past-simple (two readV maryE bookE))
known-book-roles ρ = refl

no-wonder-that : known-rejection (parse "John wonders that Mary left.") ≡ true
no-wonder-that = refl

no-think-whether : known-rejection (parse "John thinks whether Mary left.") ≡ true
no-think-whether = refl

no-think-wh : known-rejection (parse "John thinks which book Mary read.") ≡ true
no-think-wh = refl

-- An embedded subject supplies its own agreement, including when the
-- matrix verb has an unrelated tense, polarity or number.
embedded-who : RoundTrip (mary does (wh-clause knowV who present-simple (subject-site come)))
  past-affirmative "Mary knew who comes."
embedded-who = refl , refl

embedded-plural : RoundTrip (john does (wh-clause knowV (which plural plain studentN)
  present-simple (subject-site come))) present-affirmative
  "John knows which students come."
embedded-plural = refl , refl

no-embedded-plural-agreement : known-rejection (parse "John knows which students comes.") ≡ true
no-embedded-plural-agreement = refl

no-indirect-object-case : known-rejection (parse "John knows which book her read.") ≡ true
no-indirect-object-case = refl

-- Unlike "Mary read", "I read" is compatible with both tenses.
indirect-ambiguity : parse "John knows which book I read." ≡ analyses
  (analysis (john does (wh-clause knowV which-book present-simple (object-site direct (pro iP) read-gap))) present-affirmative ∷
   analysis (john does (wh-clause knowV which-book past-simple (object-site direct (pro iP) read-gap))) present-affirmative ∷ [])
indirect-ambiguity = refl

embedded-prep : RoundTrip (john does (wh-clause wonderV (which singular plain chairN)
  past-simple mary-sat-on)) present-affirmative "John wonders which chair Mary sat on."
embedded-prep = refl , refl

direct-what : RoundTrip (wh what mary-read) (ask past-simple) "What did Mary read?"
direct-what = refl , refl

embedded-what : RoundTrip (john does (wh-clause knowV what embedded-negative mary-read))
  (question (clause present-simple)) "Does John know what Mary did not read?"
embedded-what = refl , refl

embedded-what-roles : ∀ ρ → meaning ρ (john does (wh-clause knowV what embedded-negative mary-read)) ≡
  inquiry knowV johnE embedded-negative (queried what (two readV maryE thingE))
embedded-what-roles ρ = refl

nested-questions : RoundTrip
  (john does (polar-clause wonderV whether mary present-simple
    (wh-clause knowV who past-simple (subject-site leave))))
  present-affirmative "John wonders whether Mary knows who left."
nested-questions = refl , refl

indirect-long-distance : RoundTrip (mary does (wh-clause wonderV which-book past-simple reported-reading))
  present-affirmative "Mary wonders which book John said that Mary read."
indirect-long-distance = refl , refl

indirect-weather : RoundTrip (john does (polar-clause wonderV whether it will-present rain))
  present-affirmative "John wonders whether it will rain."
indirect-weather = refl , refl

-- Selection violations on either side of the clause boundary keep a tree.
odd-inquirer : Sentence
odd-inquirer = this-book does (polar-clause wonderV whether mary past-simple leave)

odd-inquirer-text : RoundTrip odd-inquirer present-affirmative "This book wonders whether Mary left."
odd-inquirer-text = refl , refl

no-inanimate-inquirer : ∀ ρ → Literal ρ odd-inquirer → ⊥
no-inanimate-inquirer ρ (() , _)

odd-indirect : Sentence
odd-indirect = john does (wh-clause knowV which-book present-simple (subject-site sleep))

odd-indirect-text : RoundTrip odd-indirect present-affirmative "John knows which book sleeps."
odd-indirect-text = refl , refl

no-indirect-sleeper : ∀ ρ → Literal ρ odd-indirect → ⊥
no-indirect-sleeper ρ (_ , ())

indirect-scope-limit : ∀ ρ → scope ρ knows-which present-affirmative ≡ outside-fragment
indirect-scope-limit ρ = refl

-- A demonstrative can head a whole NP or determine a noun. Only the
-- subject controls the finite verb. A noun inside C has its own number.
this-is-a-book : Sentence
this-is-a-book = pro thisP does (copular-np a-book)

this-text : RoundTrip this-is-a-book present-affirmative "This is a book."
this-text = refl , refl

this-question : RoundTrip this-is-a-book (question (clause present-simple)) "Is this a book?"
this-question = refl , refl

this-negative : RoundTrip this-is-a-book
  (statement (clause (infl present negative no-modal simple-aspect))) "This is not a book."
this-negative = refl , refl

pen-text : RoundTrip (pro thisP does (copular-np (common aD plain penN)))
  present-affirmative "This is a pen."
pen-text = refl , refl

that-text : RoundTrip (pro thatP does (copular-np (common aD plain appleN)))
  present-affirmative "That is an apple."
that-text = refl , refl

these-text : RoundTrip (pro theseP does (copular-np (common barePlural plain bookN)))
  present-affirmative "These are books."
these-text = refl , refl

those-text : RoundTrip (pro thoseP does (copular-np (common barePlural plain studentN)))
  present-affirmative "Those are students."
those-text = refl , refl

that-determiner : RoundTrip (common thatD plain bookN does (copular oldA))
  present-affirmative "That book is old."
that-determiner = refl , refl

those-determiner : RoundTrip (common thoseD plain bookN does (copular oldA))
  present-affirmative "Those books are old."
those-determiner = refl , refl

this-adjective : RoundTrip (pro thisP does (copular oldA)) present-affirmative "This is old."
this-adjective = refl , refl

this-object : RoundTrip (john does (read-book (pro thisP))) present-affirmative "John reads this."
this-object = refl , refl

pronoun-complement : RoundTrip (pro itP does (copular-np (pro iP))) present-affirmative "It is me."
pronoun-complement = refl , refl

student-text : RoundTrip (john does (copular-np (common aD plain studentN)))
  present-affirmative "John is a student."
student-text = refl , refl

this-agreement : known-rejection (parse "This are a book.") ≡ true
this-agreement = refl

these-agreement : known-rejection (parse "These is books.") ≡ true
these-agreement = refl

no-bare-book : known-rejection (parse "This is book.") ≡ true
no-bare-book = refl

no-plural-indefinite : known-rejection (parse "This is a books.") ≡ true
no-plural-indefinite = refl

no-wrong-article : known-rejection (parse "This is an book.") ≡ true
no-wrong-article = refl

-- Predication targets the subject, including in a modifying relative.
this-meaning : ∀ ρ → meaning ρ this-is-a-book ≡ nominal-property (ρ thisP) aD plain bookN
this-meaning ρ = refl

this-scope : ∀ ρ → scope ρ this-is-a-book present-affirmative ≡
  readings (tensed present (has-noun plain bookN (constant (ρ thisP))) ∷ [])
this-scope ρ = refl

this-literal : Literal (λ _ → bookE) this-is-a-book
this-literal = refl

relative-complement : Sentence
relative-complement = pro thatP does (copular-np book-relative)

relative-complement-text : RoundTrip relative-complement present-affirmative
  "That is the book that Mary read."
relative-complement-text = refl , refl

relative-complement-roles : ∀ ρ → meaning ρ relative-complement ≡
  restricted (ρ thatP) past-simple (two readV maryE (ρ thatP))
    (nominal-property (ρ thatP) theD plain bookN)
relative-complement-roles ρ = refl

odd-nominal : RoundTrip (john does (copular-np a-book)) present-affirmative "John is a book."
odd-nominal = refl , refl

no-literal-book : ∀ ρ → Literal ρ (john does (copular-np a-book)) → ⊥
no-literal-book ρ ()

-- Two postverbal NPs. In SVOO the recipient gets the theme. In SVOC
-- the last NP describes or identifies the object.
two-objects object-and-noun naming : Sentence
two-objects = pro theyP does (double-object giveV mary a-book)
object-and-noun = pro theyP does (object-nominal makeV mary (common aD plain teacherN))
naming = pro theyP does (object-nominal callV (pro heP) ben)

two-objects-text : RoundTrip two-objects past-affirmative "They gave Mary a book."
two-objects-text = refl , refl

teacher-text : RoundTrip object-and-noun past-affirmative "They made Mary a teacher."
teacher-text = refl , refl

naming-text : RoundTrip naming present-affirmative "They call him Ben."
naming-text = refl , refl

naming-case : known-rejection (parse "They call he Ben.") ≡ true
naming-case = refl

keep-frame : known-rejection (parse "They kept Mary a teacher.") ≡ true
keep-frame = refl

teacher-roles : ∀ ρ → meaning ρ object-and-noun ≡
  object-description makeV (ρ theyP) maryE (nominal-property maryE aD plain teacherN)
teacher-roles ρ = refl

naming-roles : ∀ ρ → meaning ρ naming ≡
  object-description callV (ρ theyP) (ρ heP) (identified-as (ρ heP) benE)
naming-roles ρ = refl

-- The direct-object frame licenses a gap without a controlled infinitive.
easy-to-persuade : Sentence
easy-to-persuade = john is-easy-to (object-gap persuadeNPV)

persuade-object : RoundTrip (mary does (transitive persuadeNPV john))
  past-affirmative "Mary persuaded John."
persuade-object = refl , refl

persuade-control : RoundTrip object-control-example past-affirmative "Mary persuaded John to leave."
persuade-control = refl , refl

persuade-tough : RoundTrip easy-to-persuade present-affirmative "John is easy to persuade."
persuade-tough = refl , refl

persuade-roles : ∀ ρ → meaning ρ easy-to-persuade ≡ difficulty easyA (two persuadeNPV personE johnE)
persuade-roles ρ = refl

persuade-literal : ∀ ρ → Literal ρ easy-to-persuade
persuade-literal ρ = refl , refl

no-doubled-patient : known-rejection (parse "John is easy to persuade him.") ≡ true
no-doubled-patient = refl

odd-persuasion : RoundTrip (this-book is-easy-to (object-gap persuadeNPV))
  present-affirmative "This book is easy to persuade."
odd-persuasion = refl , refl

no-book-patient : ∀ ρ → Literal ρ (this-book is-easy-to (object-gap persuadeNPV)) → ⊥
no-book-patient ρ (_ , ())

-- The pattern is a projection of a recovered analysis, not a parser rule.
sv-pattern : main-pattern (analysis (john does sleep) present-affirmative) ≡ SV
sv-pattern = refl

svc-pattern : main-pattern (analysis this-is-a-book (question (clause present-simple))) ≡ SVC noun-C
svc-pattern = refl

tough-pattern : main-pattern (analysis easy-to-persuade present-affirmative) ≡ SVC adjective-C
tough-pattern = refl

svo-pattern : main-pattern (analysis book-question (ask past-simple)) ≡ SVO noun-O
svo-pattern = refl

svoo-pattern : main-pattern (analysis two-objects past-affirmative) ≡ SVOO
svoo-pattern = refl

svoc-pattern : main-pattern (analysis object-and-noun past-affirmative) ≡ SVOC noun-C
svoc-pattern = refl

result-pattern : main-pattern (analysis make-example past-affirmative) ≡ SVOC adjective-C
result-pattern = refl

clause-patterns :
  (main-pattern (analysis thought present-affirmative) ≡ SVO that-O) ×
  (main-pattern (analysis knows-which present-affirmative) ≡ SVO question-O) ×
  (main-pattern (analysis enjoy-reading present-affirmative) ≡ SVO gerund-O)
clause-patterns = refl , (refl , refl)

-- Restrictive relatives. Overt who/which and that share a dependency.
-- A contact relative has its own subject and a non-subject gap.
which-relative contact-book : NP referential
which-relative = relativized theD plain bookN past-simple (marked whichR mary-read)
contact-book = relativized theD plain bookN past-simple (contact direct mary read-gap)

which-relative-text : RoundTrip (which-relative does (copular oldA))
  present-affirmative "The book which Mary read is old."
which-relative-text = refl , refl

contact-text : RoundTrip (contact-book does (copular oldA))
  present-affirmative "The book Mary read is old."
contact-text = refl , refl

contact-object : RoundTrip (john does (read-book contact-book))
  present-affirmative "John reads the book Mary read."
contact-object = refl , refl

contact-ambiguity : parse-np "the book I read" ≡
  relativized theD plain bookN present-simple (contact direct (pro iP) read-gap) ∷
  relativized theD plain bookN past-simple (contact direct (pro iP) read-gap) ∷ []
contact-ambiguity = refl

who-relative : NP referential
who-relative = relativized theD plain studentN present-simple
  (marked whoR (subject-site (read-book this-book)))

who-relative-text : RoundTrip (who-relative does (copular happyA))
  present-affirmative "The student who reads this book is happy."
who-relative-text = refl , refl

who-relative-roles : ∀ ρ → meaning ρ (who-relative does (copular happyA)) ≡
  restricted studentE present-simple (two readV studentE bookE) (property happyA studentE)
who-relative-roles ρ = refl

who-plural : RoundTrip
  (relativized thePluralD plain studentN present-simple (marked whoR (subject-site sleep))
    does (copular happyA)) present-affirmative "The students who sleep are happy."
who-plural = refl , refl

who-object : RoundTrip
  (relativized theD plain studentN past-simple
    (marked whoR (object-site direct mary (object-gap persuadeNPV))) does leave)
  past-affirmative "The student who Mary persuaded left."
who-object = refl , refl

which-subject : RoundTrip
  (relativized theD plain bookN present-simple (marked whichR (subject-site (copular oldA)))
    does (copular redA)) present-affirmative "The book which is old is red."
which-subject = refl , refl

contact-preposition : RoundTrip
  (relativized theD plain teacherN past-simple (contact prep john talk-to-gap)
    does (copular happyA)) present-affirmative "The teacher John talked to is happy."
contact-preposition = refl , refl

-- Marking and omission preserve the semantics of every object site,
-- including a stranded preposition and dependencies passing through clauses.
same-relative-body : ∀ ρ {h k g} (r : Relativizer h) x (e : NonSubject g) (y : NP k) (v : VP k g) →
  relative-body ρ x (marked r (object-site e y v)) ≡
  relative-body ρ x (contact {h} e y v)
same-relative-body ρ r x e y v = refl

no-subject-omission : parse-np "the student reads this book" ≡ []
no-subject-omission = refl

no-contact-subject : known-rejection (parse "The student reads this book is happy.") ≡ true
no-contact-subject = refl

no-personal-which : parse-np "the student which sleeps" ≡ []
no-personal-which = refl

no-book-who : parse-np "the book who Mary read" ≡ []
no-book-who = refl

no-wrong-relative-agreement : parse-np "the students who sleeps" ≡ []
no-wrong-relative-agreement = refl

no-contact-resumptive : parse-np "the book Mary read it" ≡ []
no-contact-resumptive = refl

no-contact-inversion : parse-np "the book did Mary read" ≡ []
no-contact-inversion = refl

-- Omission of complementizer that is independent of relativization.
bare-report : VP referential direct-object
bare-report = declarative-clause know-thatV zeroC mary past-simple read-gap

which-known-bare : Sentence
which-known-bare = wh which-book (object-site direct john bare-report)

known-bare-text : RoundTrip which-known-bare (ask present-simple)
  "Which book does John know Mary read?"
known-bare-text = refl , refl

same-known-question : ∀ ρ → meaning ρ which-known-bare ≡ meaning ρ which-known-book
same-known-question ρ = refl

bare-declarative : RoundTrip
  (john does (declarative-clause know-thatV zeroC mary past-simple (read-book this-book)))
  present-affirmative "John knows Mary read this book."
bare-declarative = refl , refl

demonstrative-after-know : RoundTrip
  (john does (declarative-clause know-thatV zeroC (pro thatP) present-simple (copular oldA)))
  present-affirmative "John knows that is old."
demonstrative-after-know = refl , refl

two-omissions : RoundTrip
  (relativized theD plain bookN present-simple (contact direct john bare-report) does (copular oldA))
  present-affirmative "The book John knows Mary read is old."
two-omissions = refl , refl

same-report : ∀ ρ {k g} x c (y : NP k) i (v : VP k g) z →
  read-vp ρ x (declarative-clause c zeroC y i v) z ≡ read-vp ρ x (that-clause c y i v) z
same-report ρ x c y i v z = refl

no-inverted-report : known-rejection (parse "Which book does John know did Mary read?") ≡ true
no-inverted-report = refl

no-double-report-object : known-rejection (parse "Which book does John know Mary read it?") ≡ true
no-double-report-object = refl

-- A failed search retains a prefix and a local expectation. These
-- checks also ensure that loss of lexical coverage is not a syntax error.
missing-stop-detail : parse "John sleeps" ≡
  rejected (stopped ("John" ∷ "sleeps" ∷ []) [] final-punctuation)
missing-stop-detail = refl

missing-object-detail : parse "She examines." ≡
  rejected (stopped ("She" ∷ "examines" ∷ []) [] required-object)
missing-object-detail = refl

agreement-detail : parse "This are a book." ≡
  rejected (stopped ("This" ∷ []) ("are" ∷ "a" ∷ "book" ∷ []) (finite-verb (agr third singular)))
agreement-detail = refl

relative-detail : parse "The book who Mary read is old." ≡
  rejected (stopped ("The" ∷ "book" ∷ []) ("who" ∷ "Mary" ∷ "read" ∷ "is" ∷ "old" ∷ [])
    (relative-marker nonpersonal))
relative-detail = refl

embedded-order-detail : parse "Does John know which book did Mary read?" ≡
  rejected (stopped ("Does" ∷ "John" ∷ "know" ∷ "which" ∷ "book" ∷ [])
    ("did" ∷ "Mary" ∷ "read" ∷ []) embedded-order)
embedded-order-detail = refl

unknown-is-distinct : known-rejection (parse "She glorps him.") ≡ false
unknown-is-distinct = refl

-- The same lower action can be a subject, a complement, an NP
-- modifier or a purpose. Only some of these roles license an open VP.
reading-action : ToClause
reading-action = to-clause implicit-subject simple-aspect (read-book this-book)

reading-is-fun : Sentence
reading-is-fun = to-subject reading-action does (clause-property funA)

infinitive-subject-text : RoundTrip reading-is-fun present-affirmative "To read this book is fun."
infinitive-subject-text = refl , refl

infinitive-subject-roles : ∀ ρ → meaning ρ reading-is-fun ≡ evaluates funA (two readV personE bookE)
infinitive-subject-roles ρ = refl

infinitive-subject-agreement : known-rejection (parse "To read these books are fun.") ≡ true
infinitive-subject-agreement = refl

infinitive-subject-open : known-rejection (parse "To examine is important.") ≡ true
infinitive-subject-open = refl

for-him : Sentence
for-him = to-subject (to-clause (for-subject (pro heP)) simple-aspect leave)
  does (clause-property importantA)

for-subject-text : RoundTrip for-him present-affirmative "For him to leave is important."
for-subject-text = refl , refl

for-subject-roles : ∀ ρ → meaning ρ for-him ≡ evaluates importantA (one leaveV (ρ heP))
for-subject-roles ρ = refl

no-for-nominative : known-rejection (parse "For he to leave is important.") ≡ true
no-for-nominative = refl

for-weather : RoundTrip (to-subject (to-clause (for-subject it) simple-aspect rain)
  does (clause-property importantA)) present-affirmative "For it to rain is important."
for-weather = refl , refl

for-reflexive : RoundTrip (to-subject (to-clause (for-subject (pro sheP)) simple-aspect self-exam)
  does (clause-property importantA)) present-affirmative "For her to examine herself is important."
for-reflexive = refl , refl

no-for-misbinding : known-rejection (parse "For her to examine himself is important.") ≡ true
no-for-misbinding = refl

-- In a Tough construction the for-NP supplies the lower subject.
-- The matrix subject still fills the object position, including after P.
tough-for-roles : ∀ ρ {k g} a (e : NonSubject g) x (y : NP k) b (v : VP k g) →
  meaning ρ (x does (tough-with a e (for-subject y) b v)) ≡
    difficulty a (infinitive-meaning b (vp-meaning ρ y (fill-gap e x v)))
tough-for-roles ρ a e x y b v rewrite fill-meaning ρ y e x v = refl

difficult-for : NP referential → Sentence
difficult-for x = john does (tough-with difficultA direct (for-subject x) simple-aspect (object-gap seeV))

tough-for-text : RoundTrip (difficult-for mary) present-affirmative "John is difficult for Mary to see."
tough-for-text = refl , refl

tough-for-reading : ∀ ρ → meaning ρ (difficult-for mary) ≡ difficulty difficultA (two seeV maryE johnE)
tough-for-reading ρ = refl

tough-for-literal : ∀ ρ → Literal ρ (difficult-for mary)
tough-for-literal ρ = refl , refl

tough-for-odd : RoundTrip (difficult-for this-book) present-affirmative
  "John is difficult for this book to see."
tough-for-odd = refl , refl

tough-for-inanimate : ∀ ρ → Literal ρ (difficult-for this-book) → ⊥
tough-for-inanimate ρ (() , _)

tough-for-case : RoundTrip (difficult-for (pro sheP)) present-affirmative "John is difficult for her to see."
tough-for-case = refl , refl

tough-for-prep : RoundTrip (chair does (tough-with easyA prep (for-subject mary) simple-aspect sit-on-gap))
  present-affirmative "The chair is easy for Mary to sit on."
tough-for-prep = refl , refl

tough-for-raising : RoundTrip (this-book seems-to (tough-with easyA direct (for-subject mary)
  simple-aspect read-gap)) present-affirmative "This book seems to be easy for Mary to read."
tough-for-raising = refl , refl

degree-for-text : RoundTrip (this-book does (degree-with difficultG
  (head-object direct (for-subject mary) simple-aspect read-gap)))
  present-affirmative "This book is too difficult for Mary to read."
degree-for-text = refl , refl

tough-for-nominative : known-rejection (parse "John is difficult for she to see.") ≡ true
tough-for-nominative = refl

tough-for-no-to : parse "John is difficult for Mary see." ≡
  rejected (stopped ("John" ∷ "is" ∷ "difficult" ∷ "for" ∷ "Mary" ∷ []) ("see" ∷ []) infinitive-to)
tough-for-no-to = refl

tough-no-for : parse "John is difficult Mary to see." ≡
  rejected (stopped ("John" ∷ "is" ∷ "difficult" ∷ []) ("Mary" ∷ "to" ∷ "see" ∷ []) to-or-for)
tough-no-for = refl

tough-for-filled : known-rejection (parse "John is difficult for Mary to see him.") ≡ true
tough-for-filled = refl

tough-for-intransitive : known-rejection (parse "John is difficult for Mary to sleep.") ≡ true
tough-for-intransitive = refl

goal-reading : Sentence
goal-reading = ref goalE does (copular-to reading-action)

infinitive-complement-text : RoundTrip goal-reading present-affirmative "The goal is to read this book."
infinitive-complement-text = refl , refl

infinitive-complement-roles : ∀ ρ → meaning ρ goal-reading ≡ goal-of goalE (two readV personE bookE)
infinitive-complement-roles ρ = refl

equative-actions : RoundTrip
  (to-subject (to-clause implicit-subject simple-aspect (unary liveV)) does
    (equate-clauses (to-clause implicit-subject simple-aspect (unary learnV))))
  present-affirmative "To live is to learn."
equative-actions = refl , refl

infinitive-C-pattern : main-pattern (analysis goal-reading present-affirmative) ≡ SVC infinitive-C
infinitive-C-pattern = refl

infinitive-O-pattern : pattern-of (control-s wantV (read-book this-book)) ≡ SVO infinitive-O
infinitive-O-pattern = refl

-- A possessive subject supplies the default reader; an overt for-NP
-- overrides it. The noun fills the object position in both cases.
reading-material : InfinitiveSubject referential → NP referential
reading-material s = to-modified aD plain bookN (head-object direct s simple-aspect read-gap)

have-book : Sentence
have-book = pro iP does (possess (reading-material implicit-subject))

-- The other syntax makes the book the reader. Literal excludes that reading.
reading-as-subject : NP referential
reading-as-subject = to-modified aD plain bookN (head-subject simple-aspect reading-activity)

have-book-text : TwoReadings "I have a book to read."
  (analysis (pro iP does (possess reading-as-subject)) present-affirmative)
  (analysis have-book present-affirmative)
have-book-text = refl , (refl , refl)

no-reading-book : ∀ ρ → Literal ρ (pro iP does (possess reading-as-subject)) → ⊥
no-reading-book ρ (() , _)

have-book-roles : ∀ ρ → meaning ρ have-book ≡
  infinitive-restriction bookE (two readV (ρ iP) bookE) (owns (ρ iP) bookE)
have-book-roles ρ = refl

have-book-literal : Literal (λ _ → johnE) have-book
have-book-literal = (refl , refl) , (refl , refl)

have-book-question : TwoReadings "Does John have a book to read?"
  (analysis (john does (possess reading-as-subject)) (question (clause present-simple)))
  (analysis (john does (possess (reading-material implicit-subject))) (question (clause present-simple)))
have-book-question = refl , (refl , refl)

possessive-wh : RoundTrip (wh what (object-site direct mary possess-gap))
  (ask present-simple) "What does Mary have?"
possessive-wh = refl , refl

have-for-him : Sentence
have-for-him = pro iP does (possess (reading-material (for-subject (pro heP))))

have-for-text : RoundTrip have-for-him present-affirmative "I have a book for him to read."
have-for-text = refl , refl

have-for-roles : ∀ ρ → meaning ρ have-for-him ≡
  infinitive-restriction bookE (two readV (ρ heP) bookE) (owns (ρ iP) bookE)
have-for-roles ρ = refl

no-doubled-infinitive-object : known-rejection (parse "I have a book for him to read it.") ≡ true
no-doubled-infinitive-object = refl

no-finite-to-modifier : known-rejection (parse "I have a book to reads.") ≡ true
no-finite-to-modifier = refl

infinitive-preposition : RoundTrip
  (pro iP does (possess (to-modified aD plain chairN
    (head-object prep implicit-subject simple-aspect sit-on-gap))))
  present-affirmative "I have a chair to sit on."
infinitive-preposition = refl , refl

-- A closed infinitive can still modify the noun if the noun supplies
-- the subject. This is how the passive relates to an object reading.
book-for-john book-by-john : Sentence
book-for-john = mary does (possess (reading-material (for-subject john)))
book-by-john = mary does (possess (to-modified aD plain bookN
  (head-subject simple-aspect (passive-by readV john))))

active-modifier-text : RoundTrip book-for-john present-affirmative "Mary has a book for John to read."
active-modifier-text = refl , refl

passive-modifier-text : RoundTrip book-by-john present-affirmative "Mary has a book to be read by John."
passive-modifier-text = refl , refl

modifier-voice : ∀ ρ → meaning ρ book-for-john ≡ meaning ρ book-by-john
modifier-voice ρ = refl

head-reader : Noun count → Sentence
head-reader n = pro iP does (possess (to-modified aD plain n
  (head-subject simple-aspect (read-book (pro itP)))))

teacher-reader : RoundTrip (head-reader teacherN) present-affirmative "I have a teacher to read it."
teacher-reader = refl , refl

odd-reader : RoundTrip (head-reader bookN) present-affirmative "I have a book to read it."
odd-reader = refl , refl

no-literal-reader : ∀ ρ → Literal ρ (head-reader bookN) → ⊥
no-literal-reader ρ ((() , _) , _)

modifier-binding : ∀ ρ {k g} x (e : NonSubject g) (s : InfinitiveSubject k) a (v : VP k g) y →
  modifier-meaning ρ x (head-object e s a v) y ≡
    infinitive-meaning a (read-vp ρ (actor ρ s y) v (supply e x))
modifier-binding ρ x e s a v y = refl

-- Motion and purpose share a subject. Any open object needs a binder.
came-to-see : Sentence
came-to-see = john does (purpose coming simple-aspect (transitive seeV mary))

purpose-text : RoundTrip came-to-see past-affirmative "John came to see Mary."
purpose-text = refl , refl

purpose-roles : ∀ ρ → meaning ρ came-to-see ≡
  with-purpose (one comeV johnE) (two seeV johnE maryE)
purpose-roles ρ = refl

purpose-subject : ∀ ρ x m a v →
  meaning ρ (x does (purpose m a v)) ≡
  add-modifiers (denote ρ x) (with-purpose (one (purpose-unary m) (entity ρ x))
    (infinitive-meaning a (read-vp ρ (ordinary (entity ρ x)) v tt)))
purpose-subject ρ x m a v = refl

purpose-self : RoundTrip (mary does (purpose departure simple-aspect self-exam))
  past-affirmative "Mary left to examine herself."
purpose-self = refl , refl

no-purpose-misbinding : known-rejection (parse "Mary left to examine himself.") ≡ true
no-purpose-misbinding = refl

no-purpose-gap : known-rejection (parse "John came to examine.") ≡ true
no-purpose-gap = refl

purpose-question : Sentence
purpose-question = wh who (object-site direct john (purpose coming simple-aspect (object-gap seeV)))

purpose-question-text : RoundTrip purpose-question (ask past-simple) "Who did John come to see?"
purpose-question-text = refl , refl

purpose-question-roles : ∀ ρ → meaning ρ purpose-question ≡
  queried who (with-purpose (one comeV johnE) (two seeV johnE personE))
purpose-question-roles ρ = refl

no-purpose-resumptive : known-rejection (parse "Who did John come to see him?") ≡ true
no-purpose-resumptive = refl

-- All new sites use the same nonfinite auxiliary chain.
infinitive-progressive : RoundTrip
  (to-subject (to-clause implicit-subject progressive (read-book this-book)) does (clause-property funA))
  present-affirmative "To be reading this book is fun."
infinitive-progressive = refl , refl

goal-perfect : RoundTrip
  (ref goalE does (copular-to (to-clause implicit-subject perfect (read-book this-book))))
  present-affirmative "The goal is to have read this book."
goal-perfect = refl , refl

goal-perfect-progressive : RoundTrip
  (ref goalE does (copular-to (to-clause implicit-subject perfect-progressive (read-book this-book))))
  present-affirmative "The goal is to have been reading this book."
goal-perfect-progressive = refl , refl

perfect-passive-subject : RoundTrip
  (to-subject (to-clause implicit-subject perfect (passive-by examineV mary)) does (clause-property importantA))
  present-affirmative "To have been examined by Mary is important."
perfect-passive-subject = refl , refl

no-have-finite : known-rejection (parse "The goal is to have reads this book.") ≡ true
no-have-finite = refl

-- Participles describe the nominal head. The modifier is outside
-- the finite auxiliary chain and carries no tense of its own.
reading-boy : NP referential
reading-boy = post-modified theD plain boyN (ing-modifier simple-ing (read-book a-book))

boy-reading-text : RoundTrip (reading-boy does (copular-np john)) present-affirmative
  "The boy reading a book is John."
boy-reading-text = refl , refl

boy-reading-roles : ∀ ρ → meaning ρ (reading-boy does (copular-np john)) ≡
  participle-restriction boyE (two readV boyE bookE) (identified-as boyE johnE)
boy-reading-roles ρ = refl

boy-reading-literal : ∀ ρ → Literal ρ (reading-boy does (copular-np john))
boy-reading-literal ρ = (refl , refl) , tt

boy-reading-question : RoundTrip (reading-boy does (copular happyA)) (question (clause present-simple))
  "Is the boy reading a book happy?"
boy-reading-question = refl , refl

finite-reading : RoundTrip (common theD plain boyN does (read-book a-book))
  (statement (clause (infl present positive no-modal progressive))) "The boy is reading a book."
finite-reading = refl , refl

boys-reading-text : RoundTrip (post-modified thePluralD plain boyN
  (ing-modifier simple-ing (read-book a-book)) does (copular happyA)) present-affirmative
  "The boys reading a book are happy."
boys-reading-text = refl , refl

boys-reading-agreement : known-rejection (parse "The boys reading a book is happy.") ≡ true
boys-reading-agreement = refl

reading-object : RoundTrip (mary does (thank reading-boy)) past-affirmative
  "Mary thanked the boy reading a book."
reading-object = refl , refl

reading-complement : Sentence
reading-complement = john does (copular-np
  (post-modified aD plain boyN (ing-modifier simple-ing (read-book a-book))))

reading-complement-text : RoundTrip reading-complement present-affirmative "John is a boy reading a book."
reading-complement-text = refl , refl

-- In a predicate nominal the reader is the individual being described.
reading-complement-roles : ∀ ρ → meaning ρ reading-complement ≡
  participle-restriction johnE (two readV johnE bookE) (nominal-property johnE aD plain boyN)
reading-complement-roles ρ = refl

-- The head noun supplies the subject of the same VP in a relative.
participle-subject : ∀ ρ {h} (r : Relativizer h) x v → participle-meaning ρ x (ing-modifier simple-ing v) ≡
  relative-body ρ (ordinary x) (marked r (subject-site v))
participle-subject ρ r x v = refl

-- Compare the assigned arguments, without equating the tense or
-- the purpose of the full modifiers.
participle-and-infinitive : ∀ ρ x v y → participle-meaning ρ x (ing-modifier simple-ing v) ≡
  modifier-meaning ρ (ordinary x) (head-subject simple-aspect v) y
participle-and-infinitive ρ x v y = refl

reading-relative-text : RoundTrip (relativized theD plain boyN (infl present positive no-modal progressive)
  (marked whoR (subject-site (read-book a-book))) does (copular-np john))
  present-affirmative "The boy who is reading a book is John."
reading-relative-text = refl , refl

participle-self : RoundTrip (post-modified theD plain boyN (ing-modifier simple-ing self-exam)
  does (copular-np john)) present-affirmative "The boy examining himself is John."
participle-self = refl , refl

participle-misbinding : known-rejection (parse "The boy examining herself is John.") ≡ true
participle-misbinding = refl

missing-participle-object : known-rejection (parse "The boy examining is happy.") ≡ true
missing-participle-object = refl

-- No object can escape from a participial modifier.
no-participle-escape : known-rejection (parse "Which book did the boy reading sleep?") ≡ true
no-participle-escape = refl

-- Active, reduced passive, ongoing passive and perfect forms.
written-book : NP referential
written-book = post-modified theD plain bookN (past-modifier (passive-by writeV mary) refl)

written-book-text : RoundTrip (written-book does (copular oldA)) present-affirmative
  "The book written by Mary is old."
written-book-text = refl , refl

written-book-roles : ∀ ρ → meaning ρ (written-book does (copular oldA)) ≡
  participle-restriction bookE (two writeV maryE bookE) (property oldA bookE)
written-book-roles ρ = refl

written-book-literal : ∀ ρ → Literal ρ (written-book does (copular oldA))
written-book-literal ρ = (refl , refl) , refl

passive-participle-roles : ∀ ρ x v y → participle-meaning ρ x (past-modifier (passive-by v y) refl) ≡
  add-modifiers (denote ρ y) (two v (entity ρ y) x)
passive-participle-roles ρ x v y = refl

written-book-tough : RoundTrip (written-book is-easy-to read-gap) present-affirmative
  "The book written by Mary is easy to read."
written-book-tough = refl , refl

being-fixed : RoundTrip (post-modified thePluralD plain chairN
  (ing-modifier simple-ing (passive-by fixV john)) does (copular oldA)) present-affirmative
  "The chairs being fixed by John are old."
being-fixed = refl , refl

admitted-boy : RoundTrip (post-modified theD plain boyN
  (past-modifier (admitted-to hospital) refl) does (copular-np john)) present-affirmative
  "The boy admitted to the hospital is John."
admitted-boy = refl , refl

completed-reading : RoundTrip (post-modified thePluralD plain studentN
  (ing-modifier perfect-ing (read-book this-book)) does leave) past-affirmative
  "The students having read this book left."
completed-reading = refl , refl

completed-exam : Sentence
completed-exam = post-modified thePluralD plain studentN
  (ing-modifier perfect-ing (passive-by examineV mary)) does leave

completed-exam-text : RoundTrip completed-exam past-affirmative
  "The students having been examined by Mary left."
completed-exam-text = refl , refl

completed-exam-roles : ∀ ρ → meaning ρ completed-exam ≡
  participle-restriction studentE (aspectual perfect (two examineV maryE studentE)) (one leaveV studentE)
completed-exam-roles ρ = refl

no-finite-passive-modifier : known-rejection (parse "The book wrote by Mary is old.") ≡ true
no-finite-passive-modifier = refl

no-active-past-modifier : known-rejection (parse "The boy slept is John.") ≡ true
no-active-past-modifier = refl

participle-by-case : known-rejection (parse "The book written by she is old.") ≡ true
participle-by-case = refl

-- A single word before the noun has a lexical license and still
-- has the argument structure of the corresponding verb.
pre-participle-roles : ∀ ρ x p → pre-meaning x p ≡ read-vp ρ (ordinary x) (pre-vp p) tt
pre-participle-roles ρ x p with pre-source p
... | active-ing v = refl
... | result-en v = refl
... | passive-en v = refl

sleeping-boy : RoundTrip (pre-modified theD sleepingP boyN does (copular-np john))
  present-affirmative "The sleeping boy is John."
sleeping-boy = refl , refl

running-boy : RoundTrip (post-modified theD plain boyN
  (ing-modifier simple-ing (manner (unary runV) quicklyAdv)) does (copular-np john))
  present-affirmative "The boy running quickly is John."
running-boy = refl , refl

broken-chair : RoundTrip (pre-modified aD brokenP chairN does (copular oldA))
  present-affirmative "A broken chair is old."
broken-chair = refl , refl

fallen-tree : RoundTrip (pre-modified theD fallenP treeN does (copular oldA))
  present-affirmative "The fallen tree is old."
fallen-tree = refl , refl

fallen-intransitive : pre-meaning treeE fallenP ≡ one fallV treeE
fallen-intransitive = refl

broken-passive : pre-meaning chairE brokenP ≡ two breakV personE chairE
broken-passive = refl

no-pre-object : known-rejection (parse "The reading a book boy is John.") ≡ true
no-pre-object = refl

no-pre-agent : known-rejection (parse "The written by Mary book is old.") ≡ true
no-pre-agent = refl

odd-participle : Sentence
odd-participle = post-modified theD plain bookN
  (ing-modifier simple-ing (read-book (ref boyE))) does (copular oldA)

odd-participle-text : RoundTrip odd-participle present-affirmative "The book reading a boy is old."
odd-participle-text = refl , refl

no-literal-participle : ∀ ρ → Literal ρ odd-participle → ⊥
no-literal-participle ρ ((() , _) , _)

-- The same -ing predicate in four environments. Its morphology and
-- internal arguments do not decide its role in the containing clause.
read-books : VP referential closed
read-books = read-book (common barePlural plain bookN)

reading-books : Gerund
reading-books = bare-ing simple-ing read-books

gerund-subject : Sentence
gerund-subject = ing-subject reading-books does (clause-property funA)

gerund-subject-text : RoundTrip gerund-subject present-affirmative "Reading books is fun."
gerund-subject-text = refl , refl

gerund-question : RoundTrip gerund-subject (question (clause present-simple)) "Is reading books fun?"
gerund-question = refl , refl

gerund-roles : ∀ ρ → meaning ρ gerund-subject ≡ evaluates funA (two readV personE bookE)
gerund-roles ρ = refl

gerund-literal : ∀ ρ → Literal ρ gerund-subject
gerund-literal ρ = refl , refl

gerund-agreement : known-rejection (parse "Reading books are fun.") ≡ true
gerund-agreement = refl

gerund-complement : Sentence
gerund-complement = activity-name iRef hobbyN does (equate-ing reading-books)

gerund-complement-text : RoundTrip gerund-complement present-affirmative "My hobby is reading books."
gerund-complement-text = refl , refl

hobby-roles : ∀ ρ → meaning ρ gerund-complement ≡
  equates (named-activity hobbyN (ρ iP)) (two readV (ρ iP) bookE)
hobby-roles ρ = refl

hobby-reflexive : RoundTrip (activity-name iRef hobbyN does (equate-ing (bare-ing simple-ing self-exam)))
  present-affirmative "My hobby is examining myself."
hobby-reflexive = refl , refl

reading-progressive : RoundTrip (john does read-books)
  (statement (clause (infl present positive no-modal progressive))) "John is reading books."
reading-progressive = refl , refl

reading-postmodifier : RoundTrip (post-modified theD plain boyN
  (ing-modifier simple-ing read-books) does (copular-np john))
  present-affirmative "The boy reading books is John."
reading-postmodifier = refl , refl

same-ing-roles : ∀ ρ x a v →
  gerund-meaning ρ x (bare-ing a v) ≡ participle-meaning ρ x (ing-modifier a v)
same-ing-roles ρ x a v = refl

perfect-passive-ing : Sentence
perfect-passive-ing =
  ing-subject (bare-ing perfect-ing (passive-by examineV mary)) does (clause-property importantA)

perfect-passive-ing-text : RoundTrip perfect-passive-ing present-affirmative
  "Having been examined by Mary is important."
perfect-passive-ing-text = refl , refl

perfect-passive-ing-roles : ∀ ρ → meaning ρ perfect-passive-ing ≡
  evaluates importantA (aspectual perfect (two examineV maryE personE))
perfect-passive-ing-roles ρ = refl

embedded-ing-subject : RoundTrip
  (john does (that-clause thinkV (ing-subject reading-books) present-simple (clause-property importantA)))
  present-affirmative "John thinks that reading books is important."
embedded-ing-subject = refl , refl

-- An overt actor supplies its own index, regardless of the matrix
-- subject or of whether the two case forms happen to sound alike.
mind-reading : IngActor → Sentence
mind-reading s = john does (overt-gerund mindV mind-overt s simple-ing read-books)

mind-genitive : RoundTrip (mind-reading (genitive heRef))
  (statement (clause (infl present negative no-modal simple-aspect))) "John does not mind his reading books."
mind-genitive = refl , refl

mind-objective : RoundTrip (mind-reading (objective heRef))
  (statement (clause (infl present negative no-modal simple-aspect))) "John does not mind him reading books."
mind-objective = refl , refl

mind-roles : ∀ ρ → meaning ρ (mind-reading (objective heRef)) ≡
  activity mindV johnE simple-ing (two readV (ρ heP) bookE)
mind-roles ρ = refl

overt-ing-roles : ∀ ρ x y p a v →
  gerund-meaning ρ x (explicit-ing (genitive p) a v) ≡ gerund-meaning ρ y (explicit-ing (objective p) a v)
overt-ing-roles ρ x y p a v = refl

reading-by : IngActor → Sentence
reading-by s = ing-subject (explicit-ing s simple-ing read-books) does (clause-property funA)

named-reader : RoundTrip (reading-by (genitive (name-ref johnName))) present-affirmative
  "John's reading books is fun."
named-reader = refl , refl

two-forms-of-her : parse "Her reading books is fun." ≡ analyses
  (analysis (reading-by (genitive sheRef)) present-affirmative ∷
   analysis (reading-by (objective sheRef)) present-affirmative ∷ [])
two-forms-of-her = refl

his-reflexive : RoundTrip (ing-subject (explicit-ing (genitive heRef) simple-ing self-exam)
  does (clause-property importantA)) present-affirmative "His examining himself is important."
his-reflexive = refl , refl

no-wrong-ing-reflexive : known-rejection (parse "His examining herself is important.") ≡ true
no-wrong-ing-reflexive = refl

no-nominative-ing : known-rejection (parse "I do not mind he reading books.") ≡ true
no-nominative-ing = refl

no-overt-try : known-rejection (parse "John tries his reading books.") ≡ true
no-overt-try = refl

odd-gerund : Sentence
odd-gerund = ing-subject (bare-ing simple-ing (eat (common barePlural plain bookN))) does (clause-property funA)

odd-gerund-text : RoundTrip odd-gerund present-affirmative "Eating books is fun."
odd-gerund-text = refl , refl

no-literal-gerund : ∀ ρ → Literal ρ odd-gerund → ⊥
no-literal-gerund ρ (_ , ())

-- Subject-oriented depictives preserve valence and share the subject
-- even if the verb takes an overt object or a distant filler.
depictive-pattern : ∀ {g} (v : VP referential g) d → pattern-of (depictive v d) ≡ pattern-of v
depictive-pattern v d = refl

depictive-roles : ∀ ρ {g} x (v : VP referential g) d z →
  read-vp ρ x (depictive v d) z ≡ simultaneous (read-vp ρ x v z) (secondary-meaning (referent x) d)
depictive-roles ρ x v d z = refl

tom his-office : NP referential
tom = fixed tomName
his-office = possessed heRef officeN

famous-singer tired-description : Secondary
famous-singer = secondary-noun singular (modified famousA) singerN
tired-description = secondary-adj tiredA tired-state

home-as-singer left-tired : Sentence
home-as-singer = pro sheP does (depictive (homeward comeHome) famous-singer)
left-tired = tom does (depictive (transitive leavePlaceV his-office) tired-description)

came-home-text : RoundTrip (pro sheP does (homeward comeHome)) past-affirmative "She came home."
came-home-text = refl , refl

home-as-singer-text : RoundTrip home-as-singer past-affirmative "She came home a famous singer."
home-as-singer-text = refl , refl

plural-singers : RoundTrip
  (pro theyP does (depictive (homeward comeHome) (secondary-noun plural (modified famousA) singerN)))
  past-affirmative "They came home famous singers."
plural-singers = refl , refl

no-singular-role : known-rejection (parse "They came home a famous singer.") ≡ true
no-singular-role = refl

home-as-singer-roles : ∀ ρ → meaning ρ home-as-singer ≡ simultaneous
  (toward-home (one comeV (ρ sheP))) (nominal-property (ρ sheP) aD (modified famousA) singerN)
home-as-singer-roles ρ = refl

left-office-text : RoundTrip (tom does (transitive leavePlaceV his-office)) past-affirmative
  "Tom left his office."
left-office-text = refl , refl

left-tired-text : RoundTrip left-tired past-affirmative "Tom left his office tired."
left-tired-text = refl , refl

left-tired-roles : ∀ ρ → meaning ρ left-tired ≡ simultaneous
  (possession (ρ heP) officeE (two leavePlaceV tomE officeE)) (property tiredA tomE)
left-tired-roles ρ = refl

office-possessor : ∀ ρ → meaning ρ (mary does (depictive (transitive leavePlaceV his-office) tired-description)) ≡
  simultaneous (possession (ρ heP) officeE (two leavePlaceV maryE officeE)) (property tiredA maryE)
office-possessor ρ = refl

left-tired-literal : Literal (λ _ → tomE) left-tired
left-tired-literal = (refl , (refl , (refl , refl))) , refl

office-question : Sentence
office-question = wh (which singular plain officeN)
  (object-site direct tom (depictive (object-gap leavePlaceV) tired-description))

office-question-text : RoundTrip office-question (ask past-simple) "Which office did Tom leave tired?"
office-question-text = refl , refl

office-question-roles : ∀ ρ → meaning ρ office-question ≡ queried (which singular plain officeN)
  (simultaneous (two leavePlaceV tomE officeE) (property tiredA tomE))
office-question-roles ρ = refl

made-tired : RoundTrip (tom does (object-predicate makeV mary tiredA))
  past-affirmative "Tom made Mary tired."
made-tired = refl , refl

made-tired-roles : ∀ ρ → meaning ρ (tom does (object-predicate makeV mary tiredA)) ≡
  object-property makeV tomE maryE tiredA
made-tired-roles ρ = refl

no-depictive-object : known-rejection (parse "Tom examined tired.") ≡ true
no-depictive-object = refl

no-weather-depictive : known-rejection (parse "It rains tired.") ≡ true
no-weather-depictive = refl

odd-depictive : Sentence
odd-depictive = this-book does (depictive (homeward comeHome) tired-description)

odd-depictive-text : RoundTrip odd-depictive past-affirmative "This book came home tired."
odd-depictive-text = refl , refl

no-literal-depictive : ∀ ρ → Literal ρ odd-depictive → ⊥
no-literal-depictive ρ (_ , ())

-- One new sense supplies its inflection, depictive use and selection.
-- Its entry needs no separate named witness or parser registration.
came-hungry : NP referential → Sentence
came-hungry x = x does depictive (homeward comeHome) (secondary-adj hungryA (temporary refl))

hungry-state : RoundTrip (came-hungry tom) past-affirmative "Tom came home hungry."
hungry-state = refl , refl

hungry-roles : ∀ ρ → meaning ρ (came-hungry tom) ≡
  simultaneous (toward-home (one comeV tomE)) (property hungryA tomE)
hungry-roles ρ = refl

hungry-literal : ∀ ρ → Literal ρ (came-hungry tom)
hungry-literal ρ = refl , refl

hungry-book : RoundTrip (came-hungry this-book) past-affirmative "This book came home hungry."
hungry-book = refl , refl

no-hungry-book : ∀ ρ → Literal ρ (came-hungry this-book) → ⊥
no-hungry-book ρ (_ , ())

hungry-modifier : RoundTrip (common theD (modified hungryA) boyN does copular happyA)
  present-affirmative "The hungry boy is happy."
hungry-modifier = refl , refl

hungry-comparison : RoundTrip (tom does compare-to greater hungryA mary)
  present-affirmative "Tom is hungrier than Mary."
hungry-comparison = refl , refl

hungry-superlative : RoundTrip (ranked (top {singular}) hungryA boyN contextual does copular-np tom)
  present-affirmative "The hungriest boy is Tom."
hungry-superlative = refl , refl

-- A manner reading and a use we have not assessed are different
-- decisions, although neither licenses a depictive in this fragment.
manner-excluded : state-use carefulA ≡ excluded
manner-excluded = refl

state-undecided : state-use famousA ≡ undecided
state-undecided = refl

careful-property : RoundTrip (tom does copular carefulA) present-affirmative "Tom is careful."
careful-property = refl , refl

careful-arrival : RoundTrip (tom does manner arrive carefullyAdv) past-affirmative "Tom arrived carefully."
careful-arrival = refl , refl

no-careful-as-state : parse "Tom arrived careful." ≡
  rejected (stopped ("Tom" ∷ "arrived" ∷ []) ("careful" ∷ []) (excluded-state carefulA))
no-careful-as-state = refl

no-unassessed-state : parse "Tom arrived famous." ≡
  rejected (stopped ("Tom" ∷ "arrived" ∷ []) ("famous" ∷ []) (unassessed-state famousA))
no-unassessed-state = refl

-- The short and full spellings recover the same tree and clause form.
-- Only the short one carries instructions for reconstructing the spelling.
ShortPair : Analysis → String → String → Set
ShortPair a short full =
  (parse short ≡ analyses (a ∷ [])) × (reproduce a ≡ short) ×
  (parse full ≡ analyses (expanded a ∷ [])) × (reproduce (expanded a) ≡ full)

content-of : Context → Analysis → ClauseMeaning
content-of ρ (written s f _) = interpret ρ s f

same-contraction-content : ∀ ρ a → content-of ρ a ≡ content-of ρ (expanded a)
same-contraction-content ρ (written s f edits) = refl

same-contraction-scope : ∀ ρ a → scope-of ρ a ≡ scope-of ρ (expanded a)
same-contraction-scope ρ (written s f edits) = refl

now-perfect now-progressive now-negative cannot-now : Inflection
now-perfect = infl present positive no-modal perfect
now-progressive = infl present positive no-modal progressive
now-negative = infl present negative no-modal simple-aspect
cannot-now = infl present negative (with-modal canM) simple-aspect

i-read he-reads : Sentence
i-read = pro iP does (read-book this-book)
he-reads = pro heP does (read-book this-book)

short-will : ShortPair (written i-read (statement (clause will-present)) (attach-aux ascii ∷ []))
  "I'll read this book." "I will read this book."
short-will = refl , (refl , (refl , refl))

short-have : ShortPair (written i-read (statement (clause now-perfect)) (attach-aux curly ∷ []))
  "I’ve read this book." "I have read this book."
short-have = refl , (refl , (refl , refl))

short-am : ShortPair (written (pro iP does (copular tiredA)) present-affirmative (attach-aux ascii ∷ []))
  "I'm tired." "I am tired."
short-am = refl , (refl , (refl , refl))

short-are : ShortPair (written (pro weP does (copular happyA)) present-affirmative (attach-aux ascii ∷ []))
  "We're happy." "We are happy."
short-are = refl , (refl , (refl , refl))

short-is : ShortPair (written (pro heP does (copular happyA)) present-affirmative (attach-aux ascii ∷ []))
  "He's happy." "He is happy."
short-is = refl , (refl , (refl , refl))

short-progressive : ShortPair (written (pro heP does (read-book a-book))
  (statement (clause now-progressive)) (attach-aux ascii ∷ []))
  "He's reading a book." "He is reading a book."
short-progressive = refl , (refl , (refl , refl))

short-has : ShortPair (written he-reads (statement (clause now-perfect)) (attach-aux ascii ∷ []))
  "He's read this book." "He has read this book."
short-has = refl , (refl , (refl , refl))

-- Both be + passive and have + intransitive participle survive.
is-left has-left : Analysis
is-left = written (pro heP does (passive leavePlaceV)) present-affirmative (attach-aux ascii ∷ [])
has-left = written (pro heP does leave) (statement (clause now-perfect)) (attach-aux ascii ∷ [])

two-expansions : parse "He's left." ≡ analyses (is-left ∷ has-left ∷ [])
two-expansions = refl

left-spellings : (reproduce is-left ≡ "He's left.") × (reproduce has-left ≡ "He's left.") ×
  (reproduce (expanded is-left) ≡ "He is left.") × (reproduce (expanded has-left) ≡ "He has left.")
left-spellings = refl , (refl , (refl , refl))

left-meanings : ∀ ρ →
  (content-of ρ is-left ≡ clause-meaning declarative present-simple (two leavePlaceV personE (ρ heP))) ×
  (content-of ρ has-left ≡ clause-meaning declarative now-perfect (one leaveV (ρ heP)))
left-meanings ρ = refl , refl

-- The same name can supply a possessive or a subject + finite be.
name-with-is : ShortPair (written (john does read-books)
  (statement (clause now-progressive)) (attach-aux ascii ∷ []))
  "John's reading books." "John is reading books."
name-with-is = refl , (refl , (refl , refl))

curly-owner : ShortPair (written (reading-by (genitive (name-ref johnName)))
  present-affirmative (curly-possessive ∷ []))
  "John’s reading books is fun." "John's reading books is fun."
curly-owner = refl , (refl , (refl , refl))

short-negative : ShortPair (written i-read (statement (clause now-negative))
  (unchanged ∷ contract-not ascii ∷ []))
  "I don't read this book." "I do not read this book."
short-negative = refl , (refl , (refl , refl))

same-negation : ShortPair (written (pro heP does (copular happyA)) (statement (clause now-negative))
  (unchanged ∷ contract-not curly ∷ []))
  "He isn’t happy." "He is not happy."
same-negation = refl , (refl , (refl , refl))

same-negation-after-subject : ShortPair (written (pro heP does (copular happyA))
  (statement (clause now-negative)) (attach-aux ascii ∷ []))
  "He's not happy." "He is not happy."
same-negation-after-subject = refl , (refl , (refl , refl))

short-cannot : ShortPair (written he-reads (statement (clause cannot-now))
  (unchanged ∷ contract-not ascii ∷ []))
  "He can't read this book." "He cannot read this book."
short-cannot = refl , (refl , (refl , refl))

inverted-cannot : ShortPair (written he-reads (question (clause cannot-now))
  (inverted-negative curly ∷ []))
  "Can’t he read this book?" "Can he not read this book?"
inverted-cannot = refl , (refl , (refl , refl))

inverted-do : ShortPair (written he-reads (question (clause now-negative))
  (inverted-negative ascii ∷ []))
  "Doesn't he read this book?" "Does he not read this book?"
inverted-do = refl , (refl , (refl , refl))

wh-negative-contraction : ShortPair (written (wh which-book (object-site direct john read-gap))
  (ask now-negative) (unchanged ∷ unchanged ∷ inverted-negative ascii ∷ []))
  "Which book doesn't John read?" "Which book does John not read?"
wh-negative-contraction = refl , (refl , (refl , refl))

short-in-conditional : ShortPair (written
  (linked (pro heP) (homeward goHome) (subordinate ifC) (pro heP) present-simple (copular tiredA))
  (fronted will-present) (unchanged ∷ attach-aux curly ∷ unchanged ∷ unchanged ∷ attach-aux ascii ∷ []))
  "If he’s tired, he'll go home." "If he is tired, he will go home."
short-in-conditional = refl , (refl , (refl , refl))

no-short-agreement : parse "They’s happy." ≡
  rejected (stopped [] ("They’s" ∷ "happy" ∷ []) (finite-verb (agr third plural)))
no-short-agreement = refl

short-modal-detail : parse "I’ll reads this book." ≡
  rejected (stopped ("I’ll" ∷ []) ("reads" ∷ "this" ∷ "book" ∷ []) (selected-verb bare))
short-modal-detail = refl

short-perfect-detail : parse "I've reading a book." ≡
  rejected (stopped ("I've" ∷ []) ("reading" ∷ "a" ∷ "book" ∷ []) (selected-verb participle))
short-perfect-detail = refl

no-double-not : known-rejection (parse "He isn't not tired.") ≡ true
no-double-not = refl

no-detached-aux : known-rejection (parse "I 'll read this book.") ≡ true
no-detached-aux = refl

short-unknown : parse "He’ll glorp this book." ≡ unknown-word "glorp"
short-unknown = refl

short-odd : ShortPair (written it-sleeps (statement (clause now-progressive)) (attach-aux curly ∷ []))
  "It’s sleeping." "It is sleeping."
short-odd = refl , (refl , (refl , refl))

short-odd-literal : Appropriate (ClauseMeaning.proposition
  (content-of (it-refers-to bookE) (written it-sleeps (statement (clause now-progressive))
    (attach-aux curly ∷ [])))) → ⊥
short-odd-literal = book-cannot-sleep

first-person-inversion : ShortPair (written (pro iP does (copular tiredA))
  (question (clause now-negative)) (inverted-negative ascii ∷ []))
  "Aren't I tired?" "Am I not tired?"
first-person-inversion = refl , (refl , (refl , refl))

no-first-person-arent : known-rejection (parse "I aren't tired.") ≡ true
no-first-person-arent = refl

no-aux-on-coordinator : known-rejection (parse "John sleeps and’s tired.") ≡ true
no-aux-on-coordinator = refl

-- The comma marks a supplement to the clause. Moving it changes
-- neither the participant supplied by the matrix nor the inflection.
same-supplement : ∀ ρ {k} (x : NP k) (v : VP k closed) (p : ParticipialClause k) i →
  interpret ρ (supplemented x v p) (with-participle before-main i) ≡
  interpret ρ (supplemented x v p) (with-participle after-main i)
same-supplement ρ x v p i = refl

having-read : Participle referential
having-read = ing-part perfect-ing (read-book this-book)

after-reading : Sentence
after-reading = supplemented mary leave (shared-part positive having-read)

after-reading-text : RoundTrip after-reading (with-participle before-main past-simple)
  "Having read this book, Mary left."
after-reading-text = refl , refl

after-reading-roles : ∀ ρ → meaning ρ after-reading ≡
  circumstance positive (aspectual perfect (two readV maryE bookE)) (one leaveV maryE)
after-reading-roles ρ = refl

other-reader : Sentence
other-reader = supplemented mary leave (absolute-part john positive having-read)

other-reader-text : RoundTrip other-reader (with-participle before-main past-simple)
  "John having read this book, Mary left."
other-reader-text = refl , refl

other-reader-roles : ∀ ρ → meaning ρ other-reader ≡
  circumstance positive (aspectual perfect (two readV johnE bookE)) (one leaveV maryE)
other-reader-roles ρ = refl

part-negative : Sentence
part-negative = supplemented mary leave (shared-part negative having-read)

part-negative-first : RoundTrip part-negative (with-participle before-main past-simple)
  "Not having read this book, Mary left."
part-negative-first = refl , refl

part-negative-last : RoundTrip part-negative (with-participle after-main past-simple)
  "Mary left, not having read this book."
part-negative-last = refl , refl

part-negative-local : ∀ ρ → interpret ρ part-negative (with-participle after-main past-simple) ≡
  clause-meaning declarative past-simple
    (circumstance negative (aspectual perfect (two readV maryE bookE)) (one leaveV maryE))
part-negative-local ρ = refl

-- Compare the nominal, attributive and progressive readings above.
while-reading : RoundTrip (supplemented mary leave (shared-part positive (ing-part simple-ing read-books)))
  (with-participle before-main past-simple) "Reading books, Mary left."
while-reading = refl , refl

-- With no overt subject the matrix supplies the antecedent of herself.
shared-reflexive : RoundTrip (supplemented mary leave (shared-part positive (ing-part simple-ing self-exam)))
  (with-participle before-main past-simple) "Examining herself, Mary left."
shared-reflexive = refl , refl

absolute-reflexive : RoundTrip
  (supplemented mary leave (absolute-part john positive (ing-part simple-ing self-exam)))
  (with-participle after-main past-simple) "Mary left, John examining himself."
absolute-reflexive = refl , refl

no-shared-himself : known-rejection (parse "Examining himself, Mary left.") ≡ true
no-shared-himself = refl

no-matrix-binding : known-rejection (parse "Mary left, John examining herself.") ≡ true
no-matrix-binding = refl

examined-then-left : Participle referential → Sentence
examined-then-left p = supplemented mary leave (shared-part positive p)

reduced-exam being-exam after-exam : Sentence
reduced-exam = examined-then-left (past-part (be-examined-by john) refl)
being-exam = examined-then-left (ing-part simple-ing (be-examined-by john))
after-exam = examined-then-left (ing-part perfect-ing (be-examined-by john))

reduced-exam-text : RoundTrip reduced-exam (with-participle before-main past-simple)
  "Examined by John, Mary left."
reduced-exam-text = refl , refl

being-exam-text : RoundTrip being-exam (with-participle before-main past-simple)
  "Being examined by John, Mary left."
being-exam-text = refl , refl

after-exam-text : RoundTrip after-exam (with-participle before-main past-simple)
  "Having been examined by John, Mary left."
after-exam-text = refl , refl

reduced-exam-roles : ∀ ρ → meaning ρ reduced-exam ≡
  circumstance positive (two examineV johnE maryE) (one leaveV maryE)
reduced-exam-roles ρ = refl

after-exam-roles : ∀ ρ → meaning ρ after-exam ≡
  circumstance positive (aspectual perfect (two examineV johnE maryE)) (one leaveV maryE)
after-exam-roles ρ = refl

-- Unlike weather it, the mass noun weather has a referent of its own.
weather-permitting : Sentence
weather-permitting = supplemented (pro weP) (unary goV)
  (absolute-part (ref weatherE) positive (ing-part simple-ing (unary permitV)))

weather-permitting-text : RoundTrip weather-permitting (with-participle before-main will-present)
  "Weather permitting, we will go."
weather-permitting-text = refl , refl

weather-permitting-roles : ∀ ρ → meaning ρ weather-permitting ≡
  circumstance positive (one permitV weatherE) (one goV (ρ weP))
weather-permitting-roles ρ = refl

weather-permitting-literal : Literal (λ _ → personE) weather-permitting
weather-permitting-literal = refl , refl

weather-permitting-short : ShortPair (written weather-permitting (with-participle before-main will-present)
  (unchanged ∷ unchanged ∷ unchanged ∷ attach-aux ascii ∷ []))
  "Weather permitting, we'll go." "Weather permitting, we will go."
weather-permitting-short = refl , (refl , (refl , refl))

absolute-it : RoundTrip (supplemented mary leave (absolute-part it positive (ing-part simple-ing rain)))
  (with-participle before-main past-simple) "It raining, Mary left."
absolute-it = refl , refl

absolute-there : RoundTrip (supplemented mary leave
  (absolute-part there positive (ing-part simple-ing be-a-problem)))
  (with-participle before-main past-simple) "There being a problem, Mary left."
absolute-there = refl , refl

absolute-with-rain : RoundTrip (supplemented it rain (absolute-part john positive (ing-part perfect-ing leave)))
  (with-participle before-main past-simple) "John having left, it rained."
absolute-with-rain = refl , refl

no-shared-weather : known-rejection (parse "Having read this book, it rained.") ≡ true
no-shared-weather = refl

while-reading-activity : RoundTrip (supplemented mary leave (shared-part positive (ing-part simple-ing reading-activity)))
  (with-participle before-main past-simple) "Reading, Mary left."
while-reading-activity = refl , refl

no-part-object : known-rejection (parse "Examining, Mary left.") ≡ true
no-part-object = refl

no-finite-absolute : known-rejection (parse "Weather permits, we will go.") ≡ true
no-finite-absolute = refl

no-part-comma : known-rejection (parse "Weather permitting we will go.") ≡ true
no-part-comma = refl

absolute-pronoun : RoundTrip (supplemented john leave (absolute-part (pro sheP) positive having-read))
  (with-participle before-main past-simple) "She having read this book, John left."
absolute-pronoun = refl , refl

no-objective-absolute : known-rejection (parse "Her having read this book, John left.") ≡ true
no-objective-absolute = refl

-- A referential subject can be shared even when it fails a selectional restriction.
odd-supplement : Sentence
odd-supplement = supplemented (common thisD plain chairN) (unary fallV) (shared-part positive having-read)

odd-supplement-text : RoundTrip odd-supplement (with-participle before-main past-simple)
  "Having read this book, this chair fell."
odd-supplement-text = refl , refl

no-literal-supplement : ∀ ρ → Literal ρ odd-supplement → ⊥
no-literal-supplement ρ ((() , _) , _)

-- Perception and causation. The raised object supplies the lower
-- subject, including its local agreement and reflexive binding.
the-book : NP referential
the-book = common theD plain bookN

cross-street see-it : VP referential closed
cross-street = transitive crossV (ref streetE)
see-it = transitive seeV (pro itP)

watch-crossing : EventForm seeEvent → Sentence
watch-crossing a = pro iP does (event-object seeEvent (pro heP) a cross-street)

see-whole : RoundTrip (watch-crossing whole) past-affirmative "I saw him cross the street."
see-whole = refl , refl

see-ongoing : RoundTrip (watch-crossing (ongoing refl)) past-affirmative "I saw him crossing the street."
see-ongoing = refl , refl

whole-roles : ∀ ρ → meaning ρ (watch-crossing whole) ≡ event seeEvent (ρ iP) (two crossV (ρ heP) streetE)
whole-roles ρ = refl

ongoing-roles : ∀ ρ → meaning ρ (watch-crossing (ongoing refl)) ≡
  event seeEvent (ρ iP) (aspectual progressive (two crossV (ρ heP) streetE))
ongoing-roles ρ = refl

seen-whole : RoundTrip (pro heP does (passive-event seeEvent refl (by-agent (pro iP)) whole cross-street))
  past-affirmative "He was seen by me to cross the street."
seen-whole = refl , refl

seen-ongoing : RoundTrip (pro heP does (passive-event seeEvent refl implicit-agent (ongoing refl) cross-street))
  past-affirmative "He was seen crossing the street."
seen-ongoing = refl , refl

event-voice : ∀ ρ {k} (r : EventVerb) (ok : passivizes (eventFrame r) ≡ true)
  (x : NP referential) (y : NP k) (a : EventForm r) (v : VP k closed) →
  meaning ρ (x does (event-object r y a v)) ≡
  meaning ρ (y does (passive-event r ok (by-agent x) a v))
event-voice ρ r ok x y a v = refl

hear-her : RoundTrip (pro iP does (event-object hearEvent (pro sheP) whole (unary singV)))
  past-affirmative "I heard her sing."
hear-her = refl , refl

hear-rain : RoundTrip (pro iP does (event-object hearEvent it (ongoing refl) rain))
  past-affirmative "I heard it raining."
hear-rain = refl , refl

see-reflexive : RoundTrip (pro iP does (event-object seeEvent (pro heP) whole self-exam))
  past-affirmative "I saw him examine himself."
see-reflexive = refl , refl

no-perceiver-binding : known-rejection (parse "I saw him examine myself.") ≡ true
no-perceiver-binding = refl

no-see-nominative : known-rejection (parse "I saw he cross the street.") ≡ true
no-see-nominative = refl

no-see-to : known-rejection (parse "I saw him to cross the street.") ≡ true
no-see-to = refl

no-seen-bare : known-rejection (parse "He was seen cross the street.") ≡ true
no-seen-bare = refl

-- Keep both attachments. The second reading describes the boy.
two-perceptions : parse "I saw the boy reading a book." ≡ analyses
  (analysis (pro iP does (event-object seeEvent (common theD plain boyN)
    (ongoing refl) (read-book a-book))) past-affirmative ∷
   analysis (pro iP does (transitive seeV reading-boy)) past-affirmative ∷ [])
two-perceptions = refl

odd-perceiver : Sentence
odd-perceiver = the-book does (event-object seeEvent (pro heP) whole leave)

odd-perceiver-text : RoundTrip odd-perceiver past-affirmative "The book saw him leave."
odd-perceiver-text = refl , refl

no-literal-perceiver : ∀ ρ → Literal ρ odd-perceiver → ⊥
no-literal-perceiver ρ (() , _)

-- The lower verb determines whether it needs an object.
mary-understands : RoundTrip (mary does (unary understandV)) present-affirmative "Mary sees."
mary-understands = refl , refl

mary-sees-it : RoundTrip (mary does see-it) present-affirmative "Mary sees it."
mary-sees-it = refl , refl

make-mary : VP referential closed → Sentence
make-mary v = pro theyP does (event-object makeEvent mary whole v)

make-understand : RoundTrip (make-mary (unary understandV)) present-affirmative "They make Mary see."
make-understand = refl , refl

make-see-it : RoundTrip (make-mary see-it) present-affirmative "They make Mary see it."
make-see-it = refl , refl

make-see-roles : ∀ ρ → meaning ρ (make-mary see-it) ≡ event makeEvent (ρ theyP) (two seeV maryE (ρ itP))
make-see-roles ρ = refl

make-bare-pattern : main-pattern (analysis (make-mary see-it) present-affirmative) ≡ SVOC bare-C
make-bare-pattern = refl

made-to-see : RoundTrip (mary does (passive-event makeEvent refl implicit-agent whole see-it))
  present-affirmative "Mary is made to see it."
made-to-see = refl , refl

let-leave : RoundTrip (mary does (event-object letEvent (pro heP) whole leave))
  present-affirmative "Mary lets him leave."
let-leave = refl , refl

have-fixed : Sentence
have-fixed = pro iP does (result-object haveEvent refl (pro itP) fixV (by-agent john))

have-fixed-text : RoundTrip have-fixed past-affirmative "I had it fixed by John."
have-fixed-text = refl , refl

have-fixed-roles : ∀ ρ → meaning ρ have-fixed ≡ event haveEvent (ρ iP) (two fixV johnE (ρ itP))
have-fixed-roles ρ = refl

make-read-gap : RoundTrip (wh which-book
  (object-site direct (pro theyP) (event-object makeEvent mary whole read-gap)))
  (ask past-simple) "Which book did they make Mary read?"
make-read-gap = refl , refl

made-to-read-gap : RoundTrip (wh which-book
  (object-site direct mary (passive-event makeEvent refl implicit-agent whole read-gap)))
  (ask past-simple) "Which book was Mary made to read?"
made-to-read-gap = refl , refl

no-make-to : parse "They make Mary to see it." ≡ rejected
  (stopped ("They" ∷ "make" ∷ "Mary" ∷ []) ("to" ∷ "see" ∷ "it" ∷ []) (event-start makeEvent))
no-make-to = refl

no-make-ing : known-rejection (parse "They make Mary seeing it.") ≡ true
no-make-ing = refl

make-read : RoundTrip (make-mary reading-activity) present-affirmative "They make Mary read."
make-read = refl , refl

no-make-examine-gap : known-rejection (parse "They make Mary examine.") ≡ true
no-make-examine-gap = refl

no-made-bare : known-rejection (parse "Mary was made see it.") ≡ true
no-made-bare = refl

-- Judgments. The target of the judgment fills the Tough gap.
plain-easy : RoundTrip (the-book does (copular easyAdj)) present-affirmative "The book is easy."
plain-easy = refl , refl

find-easy : RoundTrip (mary does (object-predicate findV the-book easyAdj))
  present-affirmative "Mary finds the book easy."
find-easy = refl , refl

see-as-easy : RoundTrip (mary does (object-predicate seeAsV the-book easyAdj))
  past-affirmative "Mary saw the book as easy."
see-as-easy = refl , refl

literal-see : RoundTrip (mary does (transitive seeV the-book)) past-affirmative "Mary saw the book."
literal-see = refl , refl

judgment-roles : ∀ ρ → meaning ρ (mary does (object-predicate seeAsV the-book easyAdj)) ≡
  object-property seeAsV maryE bookE easyAdj
judgment-roles ρ = refl

find-to-read : RoundTrip (mary does (object-tough findV the-book easyA direct implicit-subject simple-aspect read-gap))
  present-affirmative "Mary finds the book easy to read."
find-to-read = refl , refl

find-for-john : Sentence
find-for-john = mary does (object-tough findV the-book easyA direct (for-subject john) simple-aspect read-gap)

find-for-text : RoundTrip find-for-john present-affirmative "Mary finds the book easy for John to read."
find-for-text = refl , refl

find-for-roles : ∀ ρ → meaning ρ find-for-john ≡
  object-assessment findV maryE bookE (difficulty easyA (two readV johnE bookE))
find-for-roles ρ = refl

no-see-easy : known-rejection (parse "Mary saw the book easy.") ≡ true
no-see-easy = refl

no-find-as : known-rejection (parse "Mary finds the book as easy.") ≡ true
no-find-as = refl

no-find-filled : known-rejection (parse "Mary finds the book easy to read it.") ≡ true
no-find-filled = refl

-- ECM and finite believe have different case requirements. With a
-- by-phrase, passivization preserves the entire lower proposition.
be-teacher : VP referential closed
be-teacher = copular-np (ref teacherE)

ecm-teacher : RoundTrip (pro iP believes pro heP to be-teacher)
  present-affirmative "I believe him to be a teacher."
ecm-teacher = refl , refl

believed-teacher : RoundTrip (pro heP does (passive-ecm believeV implicit-agent simple-aspect be-teacher))
  present-affirmative "He is believed to be a teacher."
believed-teacher = refl , refl

ecm-perfect : RoundTrip (pro iP does (raise-o-with believeV (pro heP) perfect (read-book the-book)))
  present-affirmative "I believe him to have read the book."
ecm-perfect = refl , refl

believed-perfect : RoundTrip (pro heP does (passive-ecm believeV implicit-agent perfect (read-book the-book)))
  present-affirmative "He is believed to have read the book."
believed-perfect = refl , refl

ecm-by-mary : Sentence
ecm-by-mary = pro heP does (passive-ecm believeV (by-agent mary) perfect (read-book the-book))

ecm-by-text : RoundTrip ecm-by-mary present-affirmative "He is believed by Mary to have read the book."
ecm-by-text = refl , refl

ecm-by-roles : ∀ ρ → meaning ρ ecm-by-mary ≡
  orise believeV maryE (aspectual perfect (two readV (ρ heP) bookE))
ecm-by-roles ρ = refl

ecm-voice : ∀ ρ {k} r (x : NP referential) (y : NP k) a (v : VP k closed) →
  meaning ρ (x does (raise-o-with r y a v)) ≡ meaning ρ (y does (passive-ecm r (by-agent x) a v))
ecm-voice ρ r x y a v = refl

passive-ecm-gap : RoundTrip (wh which-book
  (object-site direct (pro heP) (passive-ecm believeV implicit-agent perfect read-gap)))
  (ask present-simple) "Which book is he believed to have read?"
passive-ecm-gap = refl , refl

expected-rain : RoundTrip (it does (passive-ecm expectV implicit-agent simple-aspect rain))
  present-affirmative "It is expected to rain."
expected-rain = refl , refl

believed-there : RoundTrip (there does (passive-ecm believeV implicit-agent simple-aspect be-a-problem))
  present-affirmative "There is believed to be a problem."
believed-there = refl , refl

believe-finite : DeclarativeMarker → Sentence
believe-finite m = pro iP does (declarative-clause believe-thatV m (pro heP) present-simple be-teacher)

believe-that : RoundTrip (believe-finite thatC) present-affirmative "I believe that he is a teacher."
believe-that = refl , refl

believe-zero : RoundTrip (believe-finite zeroC) present-affirmative "I believe he is a teacher."
believe-zero = refl , refl

believe-content : ∀ ρ m → meaning ρ (believe-finite m) ≡
  reported believe-thatV (ρ iP) present-simple (nominal-property (ρ heP) aD plain teacherN)
believe-content ρ m = refl

no-ecm-he : parse "I believe he to be a teacher." ≡ rejected
  (stopped ("I" ∷ "believe" ∷ []) ("he" ∷ "to" ∷ "be" ∷ "a" ∷ "teacher" ∷ []) ecm-case)
no-ecm-he = refl

no-finite-him : known-rejection (parse "I believe that him is a teacher.") ≡ true
no-finite-him = refl

no-ecm-agreement : known-rejection (parse "They is believed to be teachers.") ≡ true
no-ecm-agreement = refl

no-ecm-bare : known-rejection (parse "He is believed be a teacher.") ≡ true
no-ecm-bare = refl

-- Extraposition evaluates a whole clause. Only a referential subject
-- of tough-with supplies a missing argument to the lower predicate.
to-extraposition : ∀ ρ {k} c (s : InfinitiveSubject k) a (v : VP k closed) →
  meaning ρ (to-subject (to-clause s a v) does (clause-property c)) ≡
  meaning ρ (anticipatory-it does (extrapose-s (delayed-to c s a v)))
to-extraposition ρ c s a v = refl

tough-extraposition : ∀ ρ {k g} c (e : NonSubject g) x (s : InfinitiveSubject k) a (v : VP k g) →
  meaning ρ (x does (tough-with c e s a v)) ≡
  meaning ρ (anticipatory-it does (extrapose-s (delayed-to (toughClause c) s a (fill-gap e x v))))
tough-extraposition ρ c e x s a v rewrite fill-value ρ (actor ρ s personE) e x v = refl

mary-reading : Extraposition closed
mary-reading = delayed-to difficultClause (for-subject mary) simple-aspect (read-book the-book)

formal-subject : Sentence
formal-subject = anticipatory-it does (extrapose-s mary-reading)

delayed-reading : RoundTrip formal-subject present-affirmative "It is difficult for Mary to read the book."
delayed-reading = refl , refl

initial-reading : RoundTrip (to-subject (to-clause (for-subject mary) simple-aspect (read-book the-book))
  does (clause-property difficultClause)) present-affirmative "For Mary to read the book is difficult."
initial-reading = refl , refl

tough-reading : RoundTrip (the-book does (tough-with difficultA direct (for-subject mary) simple-aspect read-gap))
  present-affirmative "The book is difficult for Mary to read."
tough-reading = refl , refl

delayed-roles : ∀ ρ → meaning ρ formal-subject ≡ difficulty difficultA (two readV maryE bookE)
delayed-roles ρ = refl

delayed-literal : ∀ ρ → Literal ρ formal-subject
delayed-literal ρ = refl , refl

it-as-book : Sentence
it-as-book = pro itP does (tough-with difficultA direct (for-subject mary) simple-aspect read-gap)

it-as-placeholder : Sentence
it-as-placeholder = anticipatory-it does (extrapose-s
  (delayed-to (toughClause difficultA) (for-subject mary) simple-aspect reading-activity))

tough-it : TwoReadings "It is difficult for Mary to read."
  (analysis it-as-book present-affirmative) (analysis it-as-placeholder present-affirmative)
tough-it = refl , (refl , refl)

activity-it-roles : ∀ ρ → meaning ρ it-as-placeholder ≡ difficulty difficultA (one readActivityV maryE)
activity-it-roles ρ = refl

tough-it-roles : ∀ ρ → meaning ρ it-as-book ≡ difficulty difficultA (two readV maryE (ρ itP))
tough-it-roles ρ = refl

two-its : RoundTrip (anticipatory-it does (extrapose-s
  (delayed-to easyClause implicit-subject simple-aspect (read-book (pro itP)))))
  present-affirmative "It is easy to read it."
two-its = refl , refl

formal-and-weather : RoundTrip (anticipatory-it does (extrapose-s
  (delayed-to importantA (for-subject it) simple-aspect rain)))
  present-affirmative "It is important for it to rain."
formal-and-weather = refl , refl

raised-formal : RoundTrip (anticipatory-it seems-to (extrapose-s
  (delayed-to difficultClause implicit-subject simple-aspect (read-book the-book))))
  present-affirmative "It seems to be difficult to read the book."
raised-formal = refl , refl

short-formal : ShortPair (written (anticipatory-it does (extrapose-s
  (delayed-to easyClause implicit-subject simple-aspect (read-book the-book))))
  present-affirmative (attach-aux curly ∷ []))
  "It’s easy to read the book." "It is easy to read the book."
short-formal = refl , (refl , (refl , refl))

formal-polar : RoundTrip formal-subject (question (clause present-simple))
  "Is it difficult for Mary to read the book?"
formal-polar = refl , refl

formal-wh : RoundTrip (wh which-book (object-site direct anticipatory-it
  (extrapose-s (delayed-to difficultClause (for-subject mary) simple-aspect read-gap))))
  (ask present-simple) "Which book is it difficult for Mary to read?"
formal-wh = refl , refl

odd-delayed : Sentence
odd-delayed = anticipatory-it does (extrapose-s
  (delayed-to difficultClause (for-subject the-book) simple-aspect (read-book this-book)))

odd-delayed-text : RoundTrip odd-delayed present-affirmative "It is difficult for the book to read this book."
odd-delayed-text = refl , refl

odd-delayed-impossible : ∀ ρ → Literal ρ odd-delayed → ⊥
odd-delayed-impossible ρ (() , _)

-- The implicit reader with find is the evaluator, unless for supplies one.
formal-object : Sentence
formal-object = mary does (extrapose-o findIt anticipatory-it
  (delayed-to easyClause implicit-subject simple-aspect (read-book the-book)))

find-delayed : RoundTrip formal-object present-affirmative "Mary finds it easy to read the book."
find-delayed = refl , refl

find-delayed-roles : ∀ ρ → meaning ρ formal-object ≡
  clause-assessment findIt maryE (difficulty easyA (two readV maryE bookE))
find-delayed-roles ρ = refl

find-tough-roles : ∀ ρ → meaning ρ (mary does
  (object-tough findV the-book easyA direct implicit-subject simple-aspect read-gap)) ≡
  object-assessment findV maryE bookE (difficulty easyA (two readV maryE bookE))
find-tough-roles ρ = refl

find-delayed-wh : RoundTrip (wh which-book (object-site direct mary (extrapose-o findIt anticipatory-it
  (delayed-to easyClause implicit-subject simple-aspect read-gap))))
  (ask present-simple) "Which book does Mary find it easy to read?"
find-delayed-wh = refl , refl

find-delayed-reflexive : RoundTrip (mary does (extrapose-o findIt anticipatory-it
  (delayed-to easyClause implicit-subject simple-aspect self-exam)))
  present-affirmative "Mary finds it easy to examine herself."
find-delayed-reflexive = refl , refl

find-delayed-for : RoundTrip (mary does (extrapose-o findIt anticipatory-it
  (delayed-to easyClause (for-subject john) simple-aspect self-exam)))
  present-affirmative "Mary finds it easy for John to examine himself."
find-delayed-for = refl , refl

no-delayed-misbinding : known-rejection (parse "Mary finds it easy for John to examine herself.") ≡ true
no-delayed-misbinding = refl

leave-action leave-place : Sentence
leave-action = pro iP does (extrapose-o findIt anticipatory-it
  (delayed-to difficultClause implicit-subject simple-aspect leave))
leave-place = pro iP does (object-tough findV (pro itP) difficultA direct implicit-subject simple-aspect
  (object-gap leavePlaceV))

two-readings-of-it : parse "I found it difficult to leave." ≡ analyses
  (analysis leave-action past-affirmative ∷ analysis leave-place past-affirmative ∷ [])
two-readings-of-it = refl

leaving-roles : ∀ ρ → meaning ρ leave-action ≡
  clause-assessment findIt (ρ iP) (difficulty difficultA (one leaveV (ρ iP)))
leaving-roles ρ = refl

leaving-place-roles : ∀ ρ → meaning ρ leave-place ≡
  object-assessment findV (ρ iP) (ρ itP) (difficulty difficultA (two leavePlaceV (ρ iP) (ρ itP)))
leaving-place-roles ρ = refl

-- Finite clauses retain their inflection even when that is omitted.
clear-reading : DeclarativeMarker → Sentence
clear-reading m = anticipatory-it does (extrapose-s
  (delayed-that clearThat m mary present-simple (read-book the-book)))

clear-explicit : RoundTrip (clear-reading thatC) present-affirmative "It is clear that Mary reads the book."
clear-explicit = refl , refl

clear-implicit : RoundTrip (clear-reading zeroC) present-affirmative "It is clear Mary reads the book."
clear-implicit = refl , refl

clear-content : ∀ ρ m → meaning ρ (clear-reading m) ≡ evaluates-finite clearThat present-simple (two readV maryE bookE)
clear-content ρ m = refl

made-clear : RoundTrip (mary does (extrapose-o makeIt anticipatory-it
  (delayed-that clearThat thatC john past-simple leave))) past-affirmative "Mary made it clear that John left."
made-clear = refl , refl

difficult-believe : RoundTrip (anticipatory-it does (extrapose-s (delayed-to difficultClause
  implicit-subject simple-aspect (that-clause believe-thatV mary present-simple (read-book the-book)))))
  present-affirmative "It is difficult to believe that Mary reads the book."
difficult-believe = refl , refl

no-difficult-that : parse "It is difficult that Mary reads the book." ≡ rejected
  (stopped ("It" ∷ "is" ∷ "difficult" ∷ []) ("that" ∷ "Mary" ∷ "reads" ∷ "the" ∷ "book" ∷ [])
    (infinitival-evaluation difficultClause))
no-difficult-that = refl

no-formal-him : known-rejection (parse "Mary finds him easy to read the book.") ≡ true
no-formal-him = refl

no-delayed-resumption : known-rejection (parse "Which book is it easy to read it?") ≡ true
no-delayed-resumption = refl

-- A modal inverts on its own. Lexical have / need / dare require
-- do-support, while the copula of able moves across the subject.
mary-leaves : Sentence
mary-leaves = mary does leave

unmarked-modal : Modal → Polarity → Aspect → Inflection
unmarked-modal m p = infl present p (with-modal m)

must-leave : RoundTrip mary-leaves (statement (clause (unmarked-modal mustM positive simple-aspect)))
  "Mary must leave."
must-leave = refl , refl

should-question : RoundTrip mary-leaves (question (clause (unmarked-modal shouldM positive simple-aspect)))
  "Should Mary leave?"
should-question = refl , refl

shall-question : RoundTrip (pro weP does leave) (question (clause (unmarked-modal shallM positive simple-aspect)))
  "Shall we leave?"
shall-question = refl , refl

must-perfect : RoundTrip mary-leaves (statement (clause (unmarked-modal mustM positive perfect)))
  "Mary must have left."
must-perfect = refl , refl

should-perfect : RoundTrip mary-leaves (statement (clause (unmarked-modal shouldM positive perfect)))
  "Mary should have left."
should-perfect = refl , refl

should-progressive : RoundTrip (mary does (read-book the-book))
  (statement (clause (unmarked-modal shouldM positive perfect-progressive)))
  "Mary should have been reading the book."
should-progressive = refl , refl

ought-passive : RoundTrip (this-book does (passive-by readV mary))
  (statement (clause (unmarked-modal oughtM positive perfect))) "This book ought to have been read by Mary."
ought-passive = refl , refl

ought-inversion : RoundTrip mary-leaves (question (clause (unmarked-modal oughtM positive simple-aspect)))
  "Ought Mary to leave?"
ought-inversion = refl , refl

ought-negative : ShortPair (written mary-leaves (question (clause (unmarked-modal oughtM negative simple-aspect)))
  (inverted-negative ascii ∷ [])) "Oughtn't Mary to leave?" "Ought Mary not to leave?"
ought-negative = refl , (refl , (refl , refl))

should-negative : ShortPair (written mary-leaves (statement (clause (unmarked-modal shouldM negative perfect)))
  (unchanged ∷ contract-not curly ∷ [])) "Mary shouldn’t have left." "Mary should not have left."
should-negative = refl , (refl , (refl , refl))

have-to-question : RoundTrip (mary does (raise-s haveToV leave))
  (question (clause present-simple)) "Does Mary have to leave?"
have-to-question = refl , refl

obligation-past : RoundTrip (mary does (raise-s haveToV leave)) past-affirmative "Mary had to leave."
obligation-past = refl , refl

obligation-perfect : RoundTrip (mary does (raise-s haveToV leave))
  (statement (clause now-perfect)) "Mary has had to leave."
obligation-perfect = refl , refl

have-to-gap : RoundTrip (wh which-book (object-site direct mary (raise-s haveToV read-gap)))
  (ask present-simple) "Which book does Mary have to read?"
have-to-gap = refl , refl

have-to-weather : RoundTrip (it does (raise-s haveToV rain)) present-affirmative "It has to rain."
have-to-weather = refl , refl

able-inversion : RoundTrip (mary does (control-s ableA leave))
  (question (clause present-simple)) "Is Mary able to leave?"
able-inversion = refl , refl

able-future : RoundTrip (pro sheP does (control-s ableA leave))
  (statement (clause will-present)) "She will be able to leave."
able-future = refl , refl

able-perfect : RoundTrip (mary does (control-s ableA leave))
  (statement (clause now-perfect)) "Mary has been able to leave."
able-perfect = refl , refl

need-inversion : RoundTrip mary-leaves (question (clause (unmarked-modal needM positive simple-aspect)))
  "Need Mary leave?"
need-inversion = refl , refl

need-lexical : RoundTrip (mary does (raise-s needToV leave))
  (question (clause present-simple)) "Does Mary need to leave?"
need-lexical = refl , refl

need-there : RoundTrip (there does (raise-s needToV be-a-problem))
  present-affirmative "There needs to be a problem."
need-there = refl , refl

dare-inversion : RoundTrip mary-leaves (question (clause (unmarked-modal dareM positive simple-aspect)))
  "Dare Mary leave?"
dare-inversion = refl , refl

dare-lexical : RoundTrip (mary does (control-s dareV leave))
  (question (clause present-simple)) "Does Mary dare to leave?"
dare-lexical = refl , refl

dare-bare : RoundTrip (mary does (bare-dare simple-aspect leave))
  (question (clause present-simple)) "Does Mary dare leave?"
dare-bare = refl , refl

dare-agreement : RoundTrip (mary does (bare-dare simple-aspect self-exam))
  present-affirmative "Mary dares examine herself."
dare-agreement = refl , refl

dare-roles : ∀ ρ x a v → meaning ρ (x does (bare-dare a v)) ≡
  meaning ρ (x does (control-s-with dareV a v))
dare-roles ρ x a v = refl

-- The lower argument and its literal restrictions survive raising.
obligation-roles : ∀ ρ {k} (x : NP k) v → meaning ρ (x does (raise-s haveToV v)) ≡
  sr haveToV (meaning ρ (x does v))
obligation-roles ρ x v = refl

odd-obligation : RoundTrip (this-book does (raise-s haveToV sleep))
  present-affirmative "This book has to sleep."
odd-obligation = refl , refl

odd-obligation-impossible : ∀ ρ → Literal ρ (this-book does (raise-s haveToV sleep)) → ⊥
odd-obligation-impossible ρ ()

-- Scope and modal interpretation are separate from structural ambiguity.
prohibition : RoundTrip mary-leaves (statement (clause (unmarked-modal mustM negative simple-aspect)))
  "Mary must not leave."
prohibition = refl , refl

no-obligation : RoundTrip mary-leaves (statement (clause (unmarked-modal needM negative simple-aspect)))
  "Mary need not leave."
no-obligation = refl , refl

no-obligation-have : RoundTrip (mary does (raise-s haveToV leave))
  (statement (clause now-negative)) "Mary does not have to leave."
no-obligation-have = refl , refl

mary-departure : Formula 0
mary-departure = pred₁ leaveV (constant maryE)

must-not-scope : ∀ ρ → scope ρ mary-leaves (statement (clause (unmarked-modal mustM negative simple-aspect))) ≡
  readings (tensed present (modalized mustM (neg mary-departure)) ∷ [])
must-not-scope ρ = refl

need-not-scope : ∀ ρ → scope ρ mary-leaves (statement (clause (unmarked-modal needM negative simple-aspect))) ≡
  readings (tensed present (neg (modalized needM mary-departure)) ∷ [])
need-not-scope ρ = refl

unnecessary : ∀ ρ → scope ρ (mary does (raise-s haveToV leave)) (statement (clause now-negative)) ≡
  scope ρ mary-leaves (statement (clause (unmarked-modal needM negative simple-aspect)))
unnecessary ρ = refl

may-not-orders : ∀ ρ → scope ρ mary-leaves (statement (clause (unmarked-modal mayM negative simple-aspect))) ≡
  readings (tensed present (modalized mayM (neg mary-departure)) ∷
            tensed present (neg (modalized mayM mary-departure)) ∷ [])
may-not-orders ρ = refl

must-perfect-uses : modal-readings declarative (unmarked-modal mustM positive perfect) leave ≡
  modal-reading inference prior-completion unnegated ∷ modal-reading obligation prior-completion unnegated ∷ []
must-perfect-uses = refl

should-perfect-uses : modal-readings declarative (unmarked-modal shouldM positive perfect) leave ≡
  modal-reading retrospective prior-completion unnegated ∷ modal-reading expectation prior-completion unnegated ∷ []
should-perfect-uses = refl

should-perfect-scope : ∀ ρ → scope ρ mary-leaves (statement (clause (unmarked-modal shouldM positive perfect))) ≡
  readings (tensed present (modalized shouldM (aspectualized perfect mary-departure)) ∷ [])
should-perfect-scope ρ = refl

could-uses : modal-readings interrogative (infl past positive (with-modal canM) simple-aspect) leave ≡
  modal-reading ability past-time unnegated ∷ modal-reading possibility open-time unnegated ∷
  modal-reading request open-time unnegated ∷ []
could-uses = refl

could-times : ∀ ρ → scope ρ mary-leaves (statement (clause (infl past positive (with-modal canM) simple-aspect))) ≡
  readings (tensed past (modalized canM mary-departure) ∷ tensed present (modalized canM mary-departure) ∷ [])
could-times ρ = refl

might-time : ∀ ρ → scope ρ mary-leaves (statement (clause (infl past positive (with-modal mayM) perfect))) ≡
  readings (tensed present (modalized mayM (aspectualized perfect mary-departure)) ∷ [])
might-time ρ = refl

same-modal-uses : ∀ a → main-readings a ≡ main-readings (expanded a)
same-modal-uses (written s f edits) = refl

no-double-modal : known-rejection (parse "Mary must can leave.") ≡ true
no-double-modal = refl

no-modal-do : known-rejection (parse "Does Mary should leave?") ≡ true
no-modal-do = refl

no-ought-bare : parse "Ought Mary leave?" ≡ rejected
  (stopped ("Ought" ∷ "Mary" ∷ []) ("leave" ∷ []) infinitive-to)
no-ought-bare = refl

no-participle-after-have : parse "Mary should have leave." ≡ rejected
  (stopped ("Mary" ∷ "should" ∷ "have" ∷ []) ("leave" ∷ []) (selected-verb participle))
no-participle-after-have = refl

no-have-agreement : known-rejection (parse "Does Mary has to leave?") ≡ true
no-have-agreement = refl

no-plain-need : known-rejection (parse "Mary need leave.") ≡ true
no-plain-need = refl

no-need-inverted-to : known-rejection (parse "Need Mary to leave?") ≡ true
no-need-inverted-to = refl

no-dare-inverted-to : known-rejection (parse "Dare Mary to leave?") ≡ true
no-dare-inverted-to = refl

no-lexical-need-bare : known-rejection (parse "Mary needs leave.") ≡ true
no-lexical-need-bare = refl

no-able-weather : known-rejection (parse "It is able to rain.") ≡ true
no-able-weather = refl

-- Conditional uses are attached to a pair of finite clauses, not to
-- every past or perfect form in isolation.
would-simple would-perfect past-perfect : Inflection
would-simple = infl past positive (with-modal willM) simple-aspect
would-perfect = infl past positive (with-modal willM) perfect
past-perfect = infl past positive no-modal perfect

open-future-use : conditional-readings (analysis rain-condition (fronted will-present)) ≡ open-future ∷ []
open-future-use = refl

habit-condition : Sentence
habit-condition = linked john leave (subordinate ifC) mary past-simple leave

past-condition : RoundTrip habit-condition (fronted past-simple) "If Mary left, John left."
past-condition = refl , refl

past-condition-use : condition-uses habit-condition (fronted past-simple) ≡ open-past ∷ []
past-condition-use = refl

past-or-remote : RoundTrip habit-condition (fronted would-simple) "If Mary left, John would leave."
past-or-remote = refl , refl

two-conditional-uses : condition-uses habit-condition (fronted would-simple) ≡
  imagined nonpast nonpast ∷ past-habit ∷ []
two-conditional-uses = refl

two-would-uses : main-readings (analysis habit-condition (fronted would-simple)) ≡
  modal-reading conditional-result open-time unnegated ∷ modal-reading habitual past-time unnegated ∷ []
two-would-uses = refl

-- A dedicated were form, with the same gap and subject discipline as
-- an ordinary linked clause. The matrix and embedded NPs are independent.
teacher-condition : Sentence
teacher-condition = linked (pro iP) leave (subordinate ifC) (pro iP) past-simple be-teacher

teacher-were : RoundTrip teacher-condition (were-if before-main would-simple refl refl)
  "If I were a teacher, I would leave."
teacher-were = refl , refl

teacher-were-final : RoundTrip teacher-condition (were-if after-main would-simple refl refl)
  "I would leave if I were a teacher."
teacher-were-final = refl , refl

teacher-was : RoundTrip teacher-condition (fronted would-simple) "If I was a teacher, I would leave."
teacher-was = refl , refl

no-indicative-were : condition-uses teacher-condition (were-if before-main would-simple refl refl) ≡
  imagined nonpast nonpast ∷ []
no-indicative-were = refl

were-order : ∀ ρ {k l} (x : NP k) v (y : NP l) j w i slot ok →
  let s = linked x v (subordinate ifC) y j w in
  interpret ρ s (were-if before-main i slot ok) ≡ interpret ρ s (were-if after-main i slot ok)
were-order ρ x v y j w i slot ok = refl

were-you : Pronoun → Sentence
were-you p = linked (pro iP) leave (subordinate ifC) (pro iP) past-simple (copular-np (pro p))

were-you-form : ∀ p → ClauseForm (were-you p)
were-you-form p = were-if before-main would-simple refl refl

-- The ambiguity here is the number of you, not the form of be.
were-you-number : parse "If I were you, I would leave." ≡ analyses
  (analysis (were-you youSgP) (were-you-form youSgP) ∷ analysis (were-you youPlP) (were-you-form youPlP) ∷ [])
were-you-number = refl

were-you-roles : ∀ ρ p → interpret ρ (were-you p) (were-you-form p) ≡
  clause-meaning declarative would-simple
    (connection (subordinate ifC) (one leaveV (ρ iP)) past-simple (identified-as (ρ iP) (ρ p)))
were-you-roles ρ p = refl

were-progressive : RoundTrip
  (linked (pro sheP) leave (subordinate ifC) mary (infl past positive no-modal progressive) self-exam)
  (were-if before-main (infl past positive (with-modal canM) simple-aspect) refl refl)
  "If Mary were examining herself, she could leave."
were-progressive = refl , refl

were-passive : RoundTrip (linked (pro sheP) leave (subordinate ifC) mary past-simple (be-examined-by john))
  (were-if before-main (infl past positive (with-modal mayM) simple-aspect) refl refl)
  "If Mary were examined by John, she might leave."
were-passive = refl , refl

plural-were-once : RoundTrip (linked (pro theyP) leave (subordinate ifC) (pro theyP) past-simple (copular tiredA))
  (fronted would-simple) "If they were tired, they would leave."
plural-were-once = refl , refl

counterfactual : Sentence
counterfactual = linked john leave (subordinate ifC) mary past-perfect leave

past-counterfactual : RoundTrip counterfactual (fronted would-perfect)
  "If Mary had left, John would have left."
past-counterfactual = refl , refl

both-earlier : condition-uses counterfactual (fronted would-perfect) ≡ imagined earlier earlier ∷ []
both-earlier = refl

mixed-result : Sentence
mixed-result = linked john (copular happyA) (subordinate ifC) mary past-perfect leave

present-consequence : RoundTrip mixed-result (fronted would-simple)
  "If Mary had left, John would be happy."
present-consequence = refl , refl

mixed-result-use : condition-uses mixed-result (fronted would-simple) ≡ imagined earlier nonpast ∷ []
mixed-result-use = refl

mixed-premise : Sentence
mixed-premise = linked (pro sheP) (read-book the-book) (subordinate ifC) mary past-simple be-careful

past-consequence : RoundTrip mixed-premise (were-if before-main would-perfect refl refl)
  "If Mary were careful, she would have read the book."
past-consequence = refl , refl

mixed-premise-use : condition-uses mixed-premise (were-if before-main would-perfect refl refl) ≡
  imagined nonpast earlier ∷ []
mixed-premise-use = refl

-- Ordinary will in an if-clause can require a different interpretation.
-- Do not classify all combinations as a textbook open or remote pair.
other-if-use : condition-uses (linked mary leave (subordinate ifC) john will-present leave)
  (fronted will-present) ≡ other-condition ∷ []
other-if-use = refl

odd-condition : Sentence
odd-condition = linked this-book sleep (subordinate ifC) mary past-simple (copular tiredA)

odd-conditional-text : RoundTrip odd-condition (were-if before-main would-simple refl refl)
  "If Mary were tired, this book would sleep."
odd-conditional-text = refl , refl

odd-conditional-impossible : ∀ ρ → Literal ρ odd-condition → ⊥
odd-conditional-impossible ρ (() , _)

no-main-were : known-rejection (parse "I were tired.") ≡ true
no-main-were = refl

no-when-were : known-rejection (parse "When I were tired, I would leave.") ≡ true
no-when-were = refl

no-interrogative-were : known-rejection (parse "I wonder if Mary were tired.") ≡ true
no-interrogative-were = refl

no-were-misbinding : known-rejection (parse "If Mary were examining himself, she would leave.") ≡ true
no-were-misbinding = refl

no-were-will : parse "If I were a teacher, I will leave." ≡ rejected
  (stopped ("If" ∷ "I" ∷ "were" ∷ "a" ∷ "teacher" ∷ "," ∷ "I" ∷ []) ("will" ∷ "leave" ∷ []) remote-consequent)
no-were-will = refl

no-final-were-will : parse "Mary will leave if she were tired." ≡ rejected
  (stopped ("Mary" ∷ []) ("will" ∷ "leave" ∷ "if" ∷ "she" ∷ "were" ∷ "tired" ∷ []) remote-consequent)
no-final-were-will = refl

-- Both lexical forms of read have the same spelling. The auxiliary
-- determines whether the following word is a participle or a bare verb.
short-had : ShortPair (written (pro iP does leave) (statement (clause past-perfect)) (attach-aux ascii ∷ []))
  "I'd left." "I had left."
short-had = refl , (refl , (refl , refl))

short-would : ShortPair (written (pro iP does leave) (statement (clause would-simple)) (attach-aux curly ∷ []))
  "I’d leave." "I would leave."
short-would = refl , (refl , (refl , refl))

short-would-have : ShortPair (written (pro iP does leave) (statement (clause would-perfect)) (attach-aux ascii ∷ []))
  "I'd have left." "I would have left."
short-would-have = refl , (refl , (refl , refl))

d-read : Apostrophe → Inflection → Analysis
d-read p i = written (pro iP does (read-book the-book)) (statement (clause i)) (attach-aux p ∷ [])

d-read-both : parse "I'd read the book." ≡ analyses (d-read ascii past-perfect ∷ d-read ascii would-simple ∷ [])
d-read-both = refl

curly-d-read-both : parse "I’d read the book." ≡ analyses (d-read curly past-perfect ∷ d-read curly would-simple ∷ [])
curly-d-read-both = refl

d-read-spellings : ∀ p →
  (reproduce (expanded (d-read p past-perfect)) ≡ "I had read the book.") ×
  (reproduce (expanded (d-read p would-simple)) ≡ "I would read the book.")
d-read-spellings p = refl , refl

short-both-clauses : ShortPair (written (linked (pro sheP) leave (subordinate ifC) (pro heP) past-perfect leave)
  (fronted would-perfect) (unchanged ∷ attach-aux ascii ∷ unchanged ∷ unchanged ∷ attach-aux ascii ∷ []))
  "If he'd left, she'd have left." "If he had left, she would have left."
short-both-clauses = refl , (refl , (refl , refl))

short-were : ShortPair (written (linked (pro sheP) leave (subordinate ifC) mary embedded-negative (copular tiredA))
  (were-if before-main would-simple refl refl)
  (unchanged ∷ unchanged ∷ contract-not ascii ∷ unchanged ∷ unchanged ∷ attach-aux ascii ∷ []))
  "If Mary weren't tired, she'd leave." "If Mary were not tired, she would leave."
short-were = refl , (refl , (refl , refl))

same-conditional-uses : ∀ a → conditional-readings a ≡ conditional-readings (expanded a)
same-conditional-uses (written s f edits) = refl

no-d-finite : parse "I'd leaves." ≡ rejected (stopped ("I'd" ∷ []) ("leaves" ∷ []) contracted-d)
no-d-finite = refl

-- Degree and infinitival roles. The same closed VP has its subject
-- supplied by the main clause under either degree operator.
too-young old-enough : Sentence
too-young = john does (degree-with youngA (head-subject simple-aspect (read-book this-book)))
old-enough = john does (enough-with oldA (head-subject simple-aspect (read-book this-book)))

too-young-text : RoundTrip too-young present-affirmative "John is too young to read this book."
too-young-text = refl , refl

old-enough-text : RoundTrip old-enough present-affirmative "John is old enough to read this book."
old-enough-text = refl , refl

old-enough-question : RoundTrip old-enough (question (clause present-simple)) "Is John old enough to read this book?"
old-enough-question = refl , refl

old-enough-roles : ∀ ρ → meaning ρ old-enough ≡ sufficient oldA johnE (two readV johnE bookE)
old-enough-roles ρ = refl

too-young-roles : ∀ ρ → meaning ρ too-young ≡ excessive youngA johnE (two readV johnE bookE)
too-young-roles ρ = refl

enough-alone : RoundTrip (mary does (degree-adjective enoughDeg oldA)) present-affirmative "Mary is old enough."
enough-alone = refl , refl

enough-perfect : RoundTrip (john does (enough-with oldA (head-subject perfect (read-book the-book))))
  present-affirmative "John is old enough to have read the book."
enough-perfect = refl , refl

enough-passive : RoundTrip (the-book does (enough-with goodA (head-subject simple-aspect (passive readV))))
  present-affirmative "The book is good enough to be read."
enough-passive = refl , refl

enough-for : NP referential → Sentence
enough-for x = the-book does (enough-with easyAdj (head-object direct (for-subject x) simple-aspect read-gap))

enough-for-text : RoundTrip (enough-for mary) present-affirmative "The book is easy enough for Mary to read."
enough-for-text = refl , refl

enough-for-roles : ∀ ρ → meaning ρ (enough-for mary) ≡ sufficient easyAdj bookE (two readV maryE bookE)
enough-for-roles ρ = refl

enough-for-literal : ∀ ρ → Literal ρ (enough-for mary)
enough-for-literal ρ = refl , (refl , refl)

odd-enough : RoundTrip (enough-for this-book) present-affirmative "The book is easy enough for this book to read."
odd-enough = refl , refl

odd-enough-impossible : ∀ ρ → Literal ρ (enough-for this-book) → ⊥
odd-enough-impossible ρ (_ , (() , _))

enough-preposition : RoundTrip (chair does (enough-with easyAdj
  (head-object prep (for-subject (pro sheP)) simple-aspect sit-on-gap)))
  present-affirmative "The chair is easy enough for her to sit on."
enough-preposition = refl , refl

enough-raising : TwoReadings "The book seems to be easy enough to read."
  (analysis (the-book seems-to (enough-with easyAdj (head-subject simple-aspect reading-activity))) present-affirmative)
  (analysis (the-book seems-to (enough-with easyAdj
    (head-object direct implicit-subject simple-aspect read-gap))) present-affirmative)
enough-raising = refl , (refl , refl)

enough-material : Sentence
enough-material = john does (possess (to-modified enoughPlural plain bookN
  (head-object direct implicit-subject simple-aspect read-gap)))

enough-books : TwoReadings "John has enough books to read."
  (analysis (john does (possess (to-modified enoughPlural plain bookN
    (head-subject simple-aspect reading-activity)))) present-affirmative)
  (analysis enough-material present-affirmative)
enough-books = refl , (refl , refl)

enough-books-reader : ∀ ρ → meaning ρ enough-material ≡
  infinitive-restriction bookE (two readV johnE bookE) (owns johnE bookE)
enough-books-reader ρ = refl

enough-mass : RoundTrip (john does (possess (common enoughMass plain waterN)))
  present-affirmative "John has enough water."
enough-mass = refl , refl

-- The article looks at the next pronounced word on either side
-- of an adjective. The two orders are separate NP constructions.
such-good : RoundTrip (pro thisP does (copular-np (common (suchD oneCount) (modified goodA) bookN)))
  present-affirmative "This is such a good book."
such-good = refl , refl

so-good : RoundTrip (pro thisP does (copular-np (article-noun (soArt goodA) bookN)))
  present-affirmative "This is so good a book."
so-good = refl , refl

such-an : RoundTrip (pro thisP does (copular-np (common (suchD oneCount) (modified oldA) bookN)))
  present-affirmative "This is such an old book."
such-an = refl , refl

so-old-a : RoundTrip (pro thisP does (copular-np (article-noun (soArt oldA) bookN)))
  present-affirmative "This is so old a book."
so-old-a = refl , refl

so-good-an : RoundTrip (pro thisP does (copular-np (article-noun (soArt goodA) appleN)))
  present-affirmative "This is so good an apple."
so-good-an = refl , refl

too-difficult-a : RoundTrip (john does (possess (article-noun (tooArt difficultAdj) bookN)))
  present-affirmative "John has too difficult a book."
too-difficult-a = refl , refl

such-plural : RoundTrip (pro theseP does (copular-np (common (suchD manyCount) (modified goodA) bookN)))
  present-affirmative "These are such good books."
such-plural = refl , refl

such-news : RoundTrip (pro thisP does (copular-np (common (suchD uncounted) (modified goodA) newsN)))
  present-affirmative "This is such good news."
such-news = refl , refl

compared-book : Sentence
compared-book = pro thisP does (copular-np (article-noun (asArt goodA that-one) bookN))

as-good-a : RoundTrip compared-book present-affirmative "This is as good a book as that one."
as-good-a = refl , refl

as-good-standard : ∀ ρ → meaning ρ compared-book ≡ scaled-nominal (ρ thisP) (asArt goodA (ρ thatP)) bookN
as-good-standard ρ = refl

as-good-this : parse-np "as good a book as this one" ≡ article-noun (asArt goodA this-one) bookN ∷ []
as-good-this = refl

all-books : RoundTrip (common (allThe manyCount) plain bookN does (copular oldA))
  present-affirmative "All the books are old."
all-books = refl , refl

both-books : RoundTrip (common bothThe (modified oldA) bookN does (copular redA))
  present-affirmative "Both the old books are red."
both-books = refl , refl

both-participle : RoundTrip (pre-modified bothThe sleepingP boyN does (copular tiredA))
  present-affirmative "Both the sleeping boys are tired."
both-participle = refl , refl

half-book : RoundTrip (common (halfThe oneCount) plain bookN does (copular oldA))
  present-affirmative "Half the book is old."
half-book = refl , refl

half-books : RoundTrip (common (halfThe manyCount) plain bookN does (copular oldA))
  present-affirmative "Half the books are old."
half-books = refl , refl

no-books : RoundTrip (john does (possess (common (noD manyCount) plain bookN)))
  present-affirmative "John has no books."
no-books = refl , refl

no-such-book : RoundTrip (john does (possess (common (noSuchD oneCount) plain bookN)))
  present-affirmative "John has no such book."
no-such-book = refl , refl

no-taller : RoundTrip (john does (compare-to no-greater tallA mary))
  present-affirmative "John is no taller than Mary."
no-taller = refl , refl

no-less : RoundTrip (mary does (copular-np (article-noun (noLessArt john) scientistN)))
  present-affirmative "Mary is no less a scientist than John."
no-less = refl , refl

no-less-standard : ∀ ρ → meaning ρ (mary does (copular-np (article-noun (noLessArt john) scientistN))) ≡
  scaled-nominal maryE (noLessArt johnE) scientistN
no-less-standard ρ = refl

-- Phrase-level checks independent of the surrounding clause.
what-book : parse-front-degree "what a good book" ≡ whatArt oneCount (modified goodA) bookN ∷ []
what-book = refl

what-news : parse-front-degree "what good news" ≡ whatArt uncounted (modified goodA) newsN ∷ []
what-news = refl

how-problem : parse-front-degree "how difficult a problem" ≡ howArt difficultAdj problemN ∷ []
how-problem = refl

however-problem : parse-front-degree "however difficult a problem" ≡ howeverArt difficultAdj problemN ∷ []
however-problem = refl

no-what-article : parse-front-degree "what a good news" ≡ []
no-what-article = refl

no-front-object : parse-np "what a good book" ≡ []
no-front-object = refl

no-enough-before-adj : known-rejection (parse "John is enough old to read this book.") ≡ true
no-enough-before-adj = refl

no-enough-count : known-rejection (parse "John has enough book.") ≡ true
no-enough-count = refl

no-for-nominative-enough : known-rejection (parse "The book is easy enough for she to read.") ≡ true
no-for-nominative-enough = refl

no-filled-enough : known-rejection (parse "The book is easy enough for Mary to read it.") ≡ true
no-filled-enough = refl

no-bare-such : known-rejection (parse "This is such good book.") ≡ true
no-bare-such = refl

no-such-news-article : known-rejection (parse "This is such a good news.") ≡ true
no-such-news-article = refl

no-so-before-article : known-rejection (parse "This is so a good book.") ≡ true
no-so-before-article = refl

no-wrong-so-article : known-rejection (parse "This is so good a apple.") ≡ true
no-wrong-so-article = refl

no-both-singular : known-rejection (parse "Both the book is old.") ≡ true
no-both-singular = refl

no-all-singular-verb : known-rejection (parse "All the books is old.") ≡ true
no-all-singular-verb = refl

no-such-indefinite : known-rejection (parse "John has no such a book.") ≡ true
no-such-indefinite = refl

no-as-nominative : known-rejection (parse "John is as good a teacher as she.") ≡ true
no-as-nominative = refl

no-as-than : known-rejection (parse "John is as good a teacher than her.") ≡ true
no-as-than = refl

no-less-as : known-rejection (parse "John is no less a scientist as Mary.") ≡ true
no-less-as = refl

-- Negative fronting changes word order, not the clause's mood.
never-seen : Sentence
never-seen = frequent neverAdv (pro iP) (transitive seeV (common (suchD oneCount) plain thingN))

never-middle : RoundTrip never-seen (frequency-form mid-position now-perfect refl)
  "I have never seen such a thing."
never-middle = refl , refl

never-front : RoundTrip never-seen (frequency-form initial-position now-perfect refl)
  "Never have I seen such a thing."
never-front = refl , refl

never-short : ShortPair (written never-seen (frequency-form mid-position now-perfect refl) (attach-aux ascii ∷ []))
  "I've never seen such a thing." "I have never seen such a thing."
never-short = refl , (refl , (refl , refl))

never-content : ∀ ρ → interpret ρ never-seen (frequency-form initial-position now-perfect refl) ≡
  clause-meaning declarative now-perfect (frequency-of neverAdv (two seeV (ρ iP) thingE))
never-content ρ = refl

frequency-order : ∀ ρ {k} a (x : NP k) v i ok →
  let s = frequent a x v in
  interpret ρ s (frequency-form initial-position i ok) ≡ interpret ρ s (frequency-form mid-position i ok)
frequency-order ρ a x v i ok = refl

inverted-do-support : RoundTrip (frequent neverAdv john (transitive seeV mary))
  (frequency-form initial-position past-simple refl) "Never did John see Mary."
inverted-do-support = refl , refl

ordinary-frequency : RoundTrip (frequent neverAdv john (transitive seeV mary))
  (frequency-form mid-position past-simple refl) "John never saw Mary."
ordinary-frequency = refl , refl

inverted-be : RoundTrip (frequent neverAdv john (copular tiredA))
  (frequency-form initial-position present-simple refl) "Never is John tired."
inverted-be = refl , refl

inverted-passive : RoundTrip (frequent rarelyAdv mary (be-examined-by john))
  (frequency-form initial-position now-perfect refl) "Rarely has Mary been examined by John."
inverted-passive = refl , refl

inverted-seldom : RoundTrip (frequent seldomAdv (pro theyP) read-books)
  (frequency-form initial-position present-simple refl) "Seldom do they read books."
inverted-seldom = refl , refl

inverted-hardly : RoundTrip (frequent hardlyEverAdv mary leave)
  (frequency-form initial-position present-simple refl) "Hardly ever does Mary leave."
inverted-hardly = refl , refl

inverted-weather : RoundTrip (frequent neverAdv it rain)
  (frequency-form initial-position now-perfect refl) "Never has it rained."
inverted-weather = refl , refl

rare-ability : Analysis
rare-ability = analysis (frequent rarelyAdv mary leave)
  (frequency-form initial-position (infl present positive (with-modal canM) simple-aspect) refl)

need-never : RoundTrip (frequent neverAdv mary leave)
  (frequency-form mid-position (unmarked-modal needM positive simple-aspect) refl)
  "Mary need never leave."
need-never = refl , refl

never-need : RoundTrip (frequent neverAdv mary leave)
  (frequency-form initial-position (unmarked-modal needM positive simple-aspect) refl)
  "Never need Mary leave."
never-need = refl , refl

inverted-modal : parse "Rarely can Mary leave." ≡ analyses (rare-ability ∷ [])
inverted-modal = refl

-- Inversion alone does not add the request reading of a question.
inverted-not-request : main-readings rare-ability ≡
  modal-reading ability open-time unnegated ∷ modal-reading permission open-time unnegated ∷ []
inverted-not-request = refl

missing-auxiliary : parse "Never I have seen such a thing." ≡ rejected
  (stopped ("Never" ∷ []) ("I" ∷ "have" ∷ "seen" ∷ "such" ∷ "a" ∷ "thing" ∷ []) negative-inversion)
missing-auxiliary = refl

no-inverted-agreement : known-rejection (parse "Never does they read books.") ≡ true
no-inverted-agreement = refl

no-inverted-finite : known-rejection (parse "Never does John reads books.") ≡ true
no-inverted-finite = refl

no-inverted-manner : known-rejection (parse "Carefully does John read this book.") ≡ true
no-inverted-manner = refl

-- The emphatic form has the same arguments, tense and scope as the plain one.
emphatic-present : RoundTrip reading-example (emphatic present refl) "John does read this book."
emphatic-present = refl , refl

emphatic-past : RoundTrip reading-example (emphatic past refl) "John did read this book."
emphatic-past = refl , refl

emphatic-have : RoundTrip (john does (possess a-book)) (emphatic present refl) "John does have a book."
emphatic-have = refl , refl

emphatic-content : ∀ ρ {k} (x : NP k) v t ok →
  interpret ρ (simple x v) (emphatic t ok) ≡ interpret ρ (simple x v) (affirmative t)
emphatic-content ρ x v t ok = refl

emphatic-scope : ∀ ρ (x : NP referential) v t ok →
  scope ρ (simple x v) (emphatic t ok) ≡ scope ρ (simple x v) (affirmative t)
emphatic-scope ρ x v t ok = refl

emphatic-bare : parse "Mary does leaves." ≡ rejected
  (stopped ("Mary" ∷ "does" ∷ []) ("leaves" ∷ []) emphatic-verb)
emphatic-bare = refl

no-emphatic-modal : known-rejection (parse "John did could leave.") ≡ true
no-emphatic-modal = refl

no-emphatic-copula : known-rejection (parse "John does be tired.") ≡ true
no-emphatic-copula = refl

-- A focus supplies one argument. The outer it is never that participant.
subject-cleft object-cleft : Sentence
subject-cleft = cleft mary past-simple (subject-site (transitive seeV john))
object-cleft = cleft mary past-simple (object-site direct john (object-gap seeV))

cleft-subject-text : RoundTrip subject-cleft (it-cleft past positive ordinary-focus (cleft-who refl))
  "It was Mary who saw John."
cleft-subject-text = refl , refl

cleft-object-text : RoundTrip object-cleft (it-cleft past positive ordinary-focus cleft-that)
  "It was Mary that John saw."
cleft-object-text = refl , refl

cleft-object-whom : RoundTrip object-cleft (it-cleft past positive ordinary-focus (cleft-whom refl))
  "It was Mary whom John saw."
cleft-object-whom = refl , refl

cleft-object-zero : RoundTrip object-cleft (it-cleft past positive ordinary-focus cleft-zero)
  "It was Mary John saw."
cleft-object-zero = refl , refl

cleft-subject-role : ∀ ρ → meaning ρ subject-cleft ≡ focused maryE past-simple (two seeV maryE johnE)
cleft-subject-role ρ = refl

cleft-object-role : ∀ ρ → meaning ρ object-cleft ≡ focused maryE past-simple (two seeV johnE maryE)
cleft-object-role ρ = refl

cleft-preposition : RoundTrip (cleft mary past-simple (object-site prep john talk-to-gap))
  (it-cleft past positive ordinary-focus cleft-that) "It was Mary that John talked to."
cleft-preposition = refl , refl

cleft-distance : RoundTrip (cleft john past-simple (object-site direct mary
  (declarative-clause sayV zeroC (pro sheP) past-simple (object-gap seeV))))
  (it-cleft past positive ordinary-focus cleft-that) "It was John that Mary said she saw."
cleft-distance = refl , refl

cleft-negative : ShortPair (written object-cleft (it-cleft past negative ordinary-focus cleft-that)
  (unchanged ∷ contract-not ascii ∷ []))
  "It wasn't Mary that John saw." "It was not Mary that John saw."
cleft-negative = refl , (refl , (refl , refl))

cleft-short : ShortPair (written (cleft john present-simple (subject-site (read-book the-book)))
  (it-cleft present positive ordinary-focus (cleft-who refl)) (attach-aux curly ∷ []))
  "It’s John who reads the book." "It is John who reads the book."
cleft-short = refl , (refl , (refl , refl))

-- Matrix and lower tenses, polarity and agreement remain independent.
cleft-negated-focus : ∀ ρ → interpret ρ object-cleft (it-cleft present negative ordinary-focus cleft-that) ≡
  clause-meaning declarative now-negative (focused maryE past-simple (two seeV johnE maryE))
cleft-negated-focus ρ = refl

cleft-me : RoundTrip (cleft (pro iP) present-simple (subject-site (copular happyA)))
  (it-cleft present positive ordinary-focus (cleft-who refl)) "It is me who is happy."
cleft-me = refl , refl

cleft-I : RoundTrip (cleft (pro iP) present-simple (subject-site (copular happyA)))
  (it-cleft present positive formal-focus (cleft-who refl)) "It is I who am happy."
cleft-I = refl , refl

cleft-binding : RoundTrip (cleft john past-simple (subject-site (reflexive examineV)))
  (it-cleft past positive ordinary-focus (cleft-who refl)) "It was John who examined himself."
cleft-binding = refl , refl

cleft-or-relative : parse "It was the book that Mary read." ≡ analyses
  (analysis (pro itP does (copular-np book-relative)) past-affirmative ∷
   analysis (cleft the-book past-simple mary-read) (it-cleft past positive ordinary-focus cleft-that) ∷ [])
cleft-or-relative = refl

cleft-plural : parse "It is the boys who are tired." ≡ analyses
  (analysis (pro itP does (copular-np (relativized thePluralD plain boyN present-simple
    (marked whoR (subject-site (copular tiredA)))))) present-affirmative ∷
   analysis (cleft (common thePluralD plain boyN) present-simple (subject-site (copular tiredA)))
     (it-cleft present positive ordinary-focus (cleft-who refl)) ∷ [])
cleft-plural = refl

odd-cleft : Sentence
odd-cleft = cleft this-book past-simple (subject-site sleep)

odd-cleft-text : linearize odd-cleft (it-cleft past positive ordinary-focus cleft-that) ≡
  "It was this book that slept."
odd-cleft-text = refl

odd-cleft-impossible : ∀ ρ → Literal ρ odd-cleft → ⊥
odd-cleft-impossible ρ ()

no-cleft-omission : known-rejection (parse "It was John saw Mary.") ≡ true
no-cleft-omission = refl

no-cleft-whom-subject : known-rejection (parse "It was John whom saw Mary.") ≡ true
no-cleft-whom-subject = refl

no-cleft-who-book : known-rejection (parse "It was the book who Mary read.") ≡ true
no-cleft-who-book = refl

no-cleft-resumption : known-rejection (parse "It was John who Mary saw him.") ≡ true
no-cleft-resumption = refl

no-cleft-inversion : known-rejection (parse "It was John that did Mary see.") ≡ true
no-cleft-inversion = refl

no-cleft-agreement : known-rejection (parse "It is the boys who reads the book.") ≡ true
no-cleft-agreement = refl

no-cleft-copula-plural : known-rejection (parse "It were the boys who read the book.") ≡ true
no-cleft-copula-plural = refl

no-cleft-misbinding : known-rejection (parse "It was John who examined herself.") ≡ true
no-cleft-misbinding = refl

-- Degree morphology and the two possible kinds of comparison standard.
not-as-old : RoundTrip (john does (compare-to equal-degree oldA mary))
  (statement (clause now-negative)) "John is not as old as Mary."
not-as-old = refl , refl

less-careful : RoundTrip (john does (compare-to lesser carefulA mary))
  present-affirmative "John is less careful than Mary."
less-careful = refl , refl

better-than : RoundTrip (mary does (compare-to greater goodA john))
  present-affirmative "Mary is better than John."
better-than = refl , refl

older-clause : RoundTrip (john does (compare-clause greater oldA (pro sheP) present))
  present-affirmative "John is older than she is."
older-clause = refl , refl

much-older : RoundTrip (john does (compare-to much-greater oldA mary))
  present-affirmative "John is much older than Mary."
much-older = refl , refl

twice-as-old : RoundTrip (john does (compare-to twice-equal oldA mary))
  present-affirmative "John is twice as old as Mary."
twice-as-old = refl , refl

age-in-years : RoundTrip (john does (age-difference older-age (just (nominal-standard mary))))
  present-affirmative "John is two years older than Mary."
age-in-years = refl , refl

increasing-difficulty : RoundTrip (this-book does (graded increasing difficultAdj))
  present-affirmative "This book is more and more difficult."
increasing-difficulty = refl , refl

increasing-quality : RoundTrip (this-book does (graded increasing goodA))
  present-affirmative "This book is better and better."
increasing-quality = refl , refl

-- The article, set and number of a superlative NP are all recoverable.
oldest-in-class : NP referential
oldest-in-class = ranked (top {singular}) oldA boyN class-set

oldest-boy : RoundTrip (john does (copular-np oldest-in-class))
  present-affirmative "John is the oldest boy in this class."
oldest-boy = refl , refl

oldest-subject : RoundTrip (oldest-in-class does (read-book a-book))
  present-affirmative "The oldest boy in this class reads a book."
oldest-subject = refl , refl

oldest-set : ∀ ρ → meaning ρ (john does (copular-np oldest-in-class)) ≡
  ranking johnE (top {singular}) oldA boyN class-set
oldest-set ρ = refl

oldest-of-three : RoundTrip (john does (graded (highest of-three) oldA))
  present-affirmative "John is the oldest of the three."
oldest-of-three = refl , refl

best-books : RoundTrip (ranked (top {plural}) goodA bookN contextual does (copular oldA))
  present-affirmative "The best books are old."
best-books = refl , refl

one-of-books : RoundTrip (ranked one-of oldA bookN contextual does (copular redA))
  present-affirmative "One of the oldest books is red."
one-of-books = refl , refl

one-of-complement : RoundTrip (pro thisP does (copular-np (ranked one-of oldA bookN contextual)))
  present-affirmative "This is one of the oldest books."
one-of-complement = refl , refl

-- Comparison clauses share their predicate but inflect for the new subject.
more-books-clause : Sentence
more-books-clause = john does (compare-amount (object-amount readV) moreQ plain bookN (clause-standard mary present))

more-books-text : RoundTrip more-books-clause present-affirmative "John reads more books than Mary does."
more-books-text = refl , refl

more-books-roles : ∀ ρ → meaning ρ more-books-clause ≡
  quantity-comparison moreQ plain bookN (clause-standard maryE present)
    (two readV johnE bookE) (two readV maryE bookE)
more-books-roles ρ = refl

fewer-books : RoundTrip (john does
  (compare-amount (object-amount readV) fewerQ plain bookN (nominal-standard (pro sheP))))
  present-affirmative "John reads fewer books than her."
fewer-books = refl , refl

as-many-books : RoundTrip (john does
  (compare-amount (object-amount readV) asManyQ plain bookN (clause-standard (pro theyP) present)))
  present-affirmative "John reads as many books as they do."
as-many-books = refl , refl

less-water : RoundTrip (john does (compare-amount possessed-amount lessQ plain waterN (clause-standard mary past)))
  present-affirmative "John has less water than Mary did."
less-water = refl , refl

as-much-water : RoundTrip (john does (compare-amount possessed-amount asMuchQ plain waterN (nominal-standard mary)))
  present-affirmative "John has as much water as Mary."
as-much-water = refl , refl

more-water-np : RoundTrip (john does (possess (amount-noun moreQ plain waterN)))
  present-affirmative "John has more water."
more-water-np = refl , refl

fastest : RoundTrip (john does (degree-manner (unary runV) fastAdv adverb-superlative))
  present-affirmative "John runs fastest."
fastest = refl , refl

runs-faster : RoundTrip (john does
  (degree-manner (unary runV) fastAdv (adverb-standard greater (nominal-standard mary))))
  present-affirmative "John runs faster than Mary."
runs-faster = refl , refl

carefully-than-mary : AdverbDegree (NP referential)
carefully-than-mary = adverb-standard greater (clause-standard mary present)

adverb-comparison : RoundTrip (john does (degree-manner (read-book this-book) carefullyAdv carefully-than-mary))
  present-affirmative "John reads this book more carefully than Mary does."
adverb-comparison = refl , refl

adverb-question : RoundTrip (wh (which singular plain bookN)
  (object-site direct john (degree-manner read-gap carefullyAdv carefully-than-mary)))
  (ask present-simple) "Which book does John read more carefully than Mary does?"
adverb-question = refl , refl

adverb-shared-object : ∀ ρ → generic-reading ρ direct this-book
  (degree-manner read-gap carefullyAdv carefully-than-mary) ≡
  compared-events greater carefullyAdv present (two readV personE bookE) (two readV maryE bookE)
adverb-shared-object ρ = refl

-- Read has two tenses here. More can modify the activity or supply its object.
reading-more : Tense → Sentence
reading-more t = correlative (extent-change moreT (pro iP) t reading-activity)
  (extent-change moreT (pro iP) present (unary learnV))

reading-and-learning : Tense → Sentence
reading-and-learning t = correlative (amount-change moreT (pro iP) t read-gap)
  (extent-change moreT (pro iP) present (unary learnV))

paired-readings : parse "The more I read, the more I learn." ≡ analyses
  (analysis (reading-more present) paired ∷ analysis (reading-and-learning present) paired ∷
   analysis (reading-more past) paired ∷ analysis (reading-and-learning past) paired ∷ [])
paired-readings = refl

paired-roles : ∀ ρ t → meaning ρ (reading-and-learning t) ≡ correlated
  t (varying moreT (two readV (ρ iP) thingE)) present (varying moreT (one learnV (ρ iP)))
paired-roles ρ t = refl

paired-activity-roles : ∀ ρ t → meaning ρ (reading-more t) ≡ correlated
  t (varying moreT (one readActivityV (ρ iP))) present (varying moreT (one learnV (ρ iP)))
paired-activity-roles ρ t = refl

paired-adjectives : RoundTrip (correlative
  (property-change oldA john present) (property-change happyA mary present))
  paired "The older John is, the happier Mary is."
paired-adjectives = refl , refl

paired-adverb : RoundTrip (correlative (manner-change fastAdv john present (unary runV))
  (extent-change moreT mary present (unary learnV))) paired "The faster John runs, the more Mary learns."
paired-adverb = refl , refl

-- A syntactically well-formed clause can fail selection on the elided side.
odd-elided-reader : Sentence
odd-elided-reader = john does (compare-amount (object-amount readV) moreQ plain bookN (clause-standard this-book present))

odd-elided-reader-text : RoundTrip odd-elided-reader present-affirmative "John reads more books than this book does."
odd-elided-reader-text = refl , refl

no-elided-reader : ∀ ρ → Literal ρ odd-elided-reader → ⊥
no-elided-reader ρ (_ , (() , _))

no-double-superlative : known-rejection (parse "John is the most oldest boy.") ≡ true
no-double-superlative = refl

no-mixed-scale : known-rejection (parse "John is as older as Mary.") ≡ true
no-mixed-scale = refl

no-age-height : known-rejection (parse "John is two years taller than Mary.") ≡ true
no-age-height = refl

no-one-of-singular : known-rejection (parse "This is one of the oldest book.") ≡ true
no-one-of-singular = refl

no-one-of-agreement : known-rejection (parse "One of the oldest books are red.") ≡ true
no-one-of-agreement = refl

no-fewer-water : known-rejection (parse "John has fewer water.") ≡ true
no-fewer-water = refl

no-less-books : known-rejection (parse "John reads less books.") ≡ true
no-less-books = refl

no-more-singular : known-rejection (parse "John reads more book than Mary does.") ≡ true
no-more-singular = refl

no-comparison-agreement : known-rejection (parse "John reads more books than Mary do.") ≡ true
no-comparison-agreement = refl

no-comparison-case : known-rejection (parse "John reads more books than her does.") ≡ true
no-comparison-case = refl

no-comparison-aux : known-rejection (parse "John is older than Mary does.") ≡ true
no-comparison-aux = refl

no-adverb-double : known-rejection (parse "John runs more faster than Mary.") ≡ true
no-adverb-double = refl

no-second-degree : known-rejection (parse "The more John reads, Mary learns.") ≡ true
no-second-degree = refl

no-paired-inversion : known-rejection (parse "The more does John read, the more Mary learns.") ≡ true
no-paired-inversion = refl

-- Degree fronting preserves the grammatical role of the initial phrase.
book-front : FrontDegree
book-front = whatArt oneCount (modified goodA) bookN

book-exclamation : Sentence
book-exclamation = exclamation book-front (nominal-predicate refl (pro itP) present)

book-bang : RoundTrip book-exclamation (exclaim bang) "What a good book it is!"
book-bang = refl , refl

book-period : RoundTrip book-exclamation (exclaim period) "What a good book it is."
book-period = refl , refl

same-exclamation : ∀ ρ → interpret ρ book-exclamation (exclaim period) ≡
  interpret ρ book-exclamation (exclaim bang)
same-exclamation ρ = refl

book-complement : ∀ ρ → meaning ρ book-exclamation ≡ high-degree book-front
  (meaning ρ (pro itP does (copular-np (common aD (modified goodA) bookN))))
book-complement ρ = refl

this-exclamation : RoundTrip (exclamation book-front (nominal-predicate refl (pro thisP) present))
  (exclaim bang) "What a good book this is!"
this-exclamation = refl , refl

book-as-object : Sentence
book-as-object = exclamation book-front (fronted-object refl mary present-simple read-gap)

object-exclamation : RoundTrip book-as-object (exclaim bang) "What a good book Mary reads!"
object-exclamation = refl , refl

object-exclamation-roles : ∀ ρ → meaning ρ book-as-object ≡
  high-degree book-front (two readV maryE bookE)
object-exclamation-roles ρ = refl

good-exclamation : RoundTrip (exclamation (howAdj goodA) (adjectival-predicate this-book present))
  (exclaim bang) "How good this book is!"
good-exclamation = refl , refl

-- The same degree and predicate in a direct question and an exclamation.
problem-front : FrontDegree
problem-front = howArt difficultAdj problemN

problem-body : DegreeBody problem-front
problem-body = nominal-predicate refl (pro itP) present

problem-question : RoundTrip (how-question problem-front refl problem-body)
  ask-how "How difficult a problem is it?"
problem-question = refl , refl

problem-exclamation : RoundTrip (exclamation problem-front problem-body)
  (exclaim bang) "How difficult a problem it is!"
problem-exclamation = refl , refl

problem-inquiry : ∀ ρ → meaning ρ (how-question problem-front refl problem-body) ≡
  degree-inquiry problem-front (nominal-property (ρ itP) aD (modified difficultAdj) problemN)
problem-inquiry ρ = refl

embedded-how : Sentence
embedded-how = pro iP does (how-clause knowV (howAdj difficultAdj) refl (adjectival-predicate (pro itP) present))

embedded-how-text : RoundTrip embedded-how present-affirmative "I know how difficult it is."
embedded-how-text = refl , refl

embedded-how-roles : ∀ ρ → meaning ρ embedded-how ≡
  inquiry knowV (ρ iP) present-simple (degree-inquiry (howAdj difficultAdj) (property difficultAdj (ρ itP)))
embedded-how-roles ρ = refl

careful-body : DegreeBody (howAdv carefullyAdv)
careful-body = fronted-manner (pro sheP) present-simple reading-activity

careful-exclamation : RoundTrip (exclamation (howAdv carefullyAdv) careful-body)
  (exclaim bang) "How carefully she reads!"
careful-exclamation = refl , refl

careful-inquiry : RoundTrip (how-question (howAdv carefullyAdv) refl careful-body)
  ask-how "How carefully does she read?"
careful-inquiry = refl , refl

embedded-careful : RoundTrip (pro iP does (how-clause knowV (howAdv carefullyAdv) refl careful-body))
  present-affirmative "I know how carefully she reads."
embedded-careful = refl , refl

manner-exclamation : ∀ ρ → degree-content ρ (howAdv carefullyAdv) careful-body ≡
  manner-of carefullyAdv (one readActivityV (ρ sheP))
manner-exclamation ρ = refl

careful-progressive : ShortPair (written (exclamation (howAdv carefullyAdv)
  (fronted-manner (pro sheP) now-progressive (read-book this-book))) (exclaim bang)
  (unchanged ∷ unchanged ∷ attach-aux ascii ∷ []))
  "How carefully she's reading this book!" "How carefully she is reading this book!"
careful-progressive = refl , (refl , (refl , refl))

odd-careful-reader : Sentence
odd-careful-reader = exclamation (howAdv carefullyAdv) (fronted-manner this-book present-simple reading-activity)

odd-careful-text : RoundTrip odd-careful-reader (exclaim bang) "How carefully this book reads!"
odd-careful-text = refl , refl

no-literal-careful-reader : ∀ ρ → Literal ρ odd-careful-reader → ⊥
no-literal-careful-reader ρ ()

-- No tense or subject is supplied by a free-standing phrase.
flower-front : FrontDegree
flower-front = whatArt manyCount (modified beautifulA) flowerN

short-flowers : RoundTrip (short-exclamation flower-front refl) exclaim-alone "What beautiful flowers!"
short-flowers = refl , refl

no-flower-tense : ∀ ρ → interpret ρ (short-exclamation flower-front refl) exclaim-alone ≡
  message (exclamative nothing) (exclamative-phrase flower-front)
no-flower-tense ρ = refl

short-news : RoundTrip (short-exclamation (whatArt uncounted (modified goodA) newsN) refl)
  exclaim-alone "What good news!"
short-news = refl , refl

short-beautiful : RoundTrip (short-exclamation (howAdj beautifulA) refl) exclaim-alone "How beautiful!"
short-beautiful = refl , refl

short-old : RoundTrip (short-exclamation (whatArt oneCount (modified oldA) bookN) refl)
  exclaim-alone "What an old book!"
short-old = refl , refl

no-what-singular : known-rejection (parse "What good book it is!") ≡ true
no-what-singular = refl

no-what-plural-article : known-rejection (parse "What a beautiful flowers!") ≡ true
no-what-plural-article = refl

no-what-mass-article : known-rejection (parse "What a good news!") ≡ true
no-what-mass-article = refl

no-what-resumption : known-rejection (parse "What a good book Mary reads it!") ≡ true
no-what-resumption = refl

no-how-object-gap : known-rejection (parse "How carefully she examines!") ≡ true
no-how-object-gap = refl

no-how-agreement : known-rejection (parse "How good these books is!") ≡ true
no-how-agreement = refl

no-how-direct-order : known-rejection (parse "How difficult a problem it is?") ≡ true
no-how-direct-order = refl

no-how-embedded-order : known-rejection (parse "I know how difficult is it.") ≡ true
no-how-embedded-order = refl

no-how-article-first : known-rejection (parse "How a good book it is!") ≡ true
no-how-article-first = refl

no-however-exclamation : known-rejection (parse "However difficult a problem!") ≡ true
no-however-exclamation = refl

no-fragment-period : known-rejection (parse "What good news.") ≡ true
no-fragment-period = refl

-- Free relatives bind a local participant. Their external role is
-- determined independently by the argument position of the whole NP.
first-arrival : NP referential
first-arrival = free-relative who present-simple (subject-site (first-place (unary comeV)))

first-wins : RoundTrip (first-arrival does (unary winV))
  present-affirmative "Whoever comes first wins."
first-wins = refl , refl

first-wins-roles : ∀ ρ → meaning ρ (first-arrival does (unary winV)) ≡
  free-choice who present-simple (first-in-order (one comeV personE)) (one winV personE)
first-wins-roles ρ = refl

first-wins-literal : ∀ ρ → Literal ρ (first-arrival does (unary winV))
first-wins-literal ρ = refl , refl

inner-subject-outer-object : RoundTrip
  (pro iP does (transitive thankV (free-relative who present-simple (subject-site (unary winV)))))
  present-affirmative "I thank whoever wins."
inner-subject-outer-object = refl , refl

seen-winner : Sentence
seen-winner = free-relative who present-simple (object-site direct mary (object-gap seeV)) does (unary winV)

inner-object-outer-subject : RoundTrip seen-winner present-affirmative "Whoever Mary sees wins."
inner-object-outer-subject = refl , refl

seen-winner-roles : ∀ ρ → meaning ρ seen-winner ≡
  free-choice who present-simple (two seeV maryE personE) (one winV personE)
seen-winner-roles ρ = refl

free-preposition : RoundTrip
  (free-relative who present-simple (object-site prep john (prep-gap talkToV)) does (unary winV))
  present-affirmative "Whoever John talks to wins."
free-preposition = refl , refl

read-selection : WhPhrase → Binary → NP referential → Sentence
read-selection w v x = pro iP does (read-book (free-relative w present-simple
  (object-site direct x (object-gap v))))

future-selection : WhPhrase → Binary → Pronoun → Analysis
future-selection w v p = analysis (read-selection w v (pro p)) (statement (clause will-present))

-- Singular and plural you are homographs. Neither is the object of read.
read-whatever : TwoReadings "I will read whatever you recommend."
  (future-selection what recommendV youSgP) (future-selection what recommendV youPlP)
read-whatever = refl , (refl , refl)

read-whichever : TwoReadings "I will read whichever book you choose."
  (future-selection which-book chooseV youSgP) (future-selection which-book chooseV youPlP)
read-whichever = refl , (refl , refl)

selection-roles : ∀ ρ w v p → meaning ρ (read-selection w v (pro p)) ≡
  free-choice w present-simple (two v (ρ p) (representative w)) (two readV (ρ iP) (representative w))
selection-roles ρ w v p = refl

free-plural : RoundTrip (free-relative (which plural plain bookN) present-simple
  (object-site direct mary (object-gap chooseV)) does (copular redA))
  present-affirmative "Whichever books Mary chooses are red."
free-plural = refl , refl

free-short : ShortPair (written (pro iP does (read-book (free-relative what now-perfect
    (object-site direct (pro sheP) (object-gap recommendV))))) (statement (clause will-present))
  (unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ attach-aux ascii ∷ []))
  "I will read whatever she's recommended." "I will read whatever she has recommended."
free-short = refl , (refl , (refl , refl))

odd-sleeper-choice : Sentence
odd-sleeper-choice = free-relative which-book present-simple (object-site direct mary (object-gap chooseV)) does sleep

odd-sleeper-text : RoundTrip odd-sleeper-choice present-affirmative "Whichever book Mary chooses sleeps."
odd-sleeper-text = refl , refl

no-literal-book-sleeper : ∀ ρ → Literal ρ odd-sleeper-choice → ⊥
no-literal-book-sleeper ρ (_ , ())

-- The adjunct does not fill a matrix argument. The nominal dependency
-- inside it is the same with either marker, in either position.
stay-despite : EverMarker → EverClause → Sentence
stay-despite m e = with-ever (pro iP) (unary stayV) nothing m e

what-happens : EverClause
what-happens = nominal-ever what present-simple (subject-site (unary happenV))

whatever-happens : RoundTrip (stay-despite suffix-ever what-happens)
  (ever-order initial-ever will-present plain-main) "Whatever happens, I will stay."
whatever-happens = refl , refl

no-matter-what : RoundTrip (stay-despite no-matter what-happens)
  (ever-order initial-ever will-present plain-main) "No matter what happens, I will stay."
no-matter-what = refl , refl

final-whatever : RoundTrip (stay-despite suffix-ever what-happens)
  (ever-order final-ever will-present plain-main) "I will stay, whatever happens."
final-whatever = refl , refl

same-concession : ∀ ρ {k} (x : NP k) v a w i d →
  meaning ρ (with-ever x v a suffix-ever (nominal-ever w i d)) ≡
  meaning ρ (with-ever x v a no-matter (nominal-ever w i d))
same-concession ρ x v a w i d = refl

independent-roles : ∀ ρ → meaning ρ (stay-despite suffix-ever what-happens) ≡
  across-alternatives (participant-range what) (concessive ∷ []) present-simple
    (one happenV thingE) (one stayV (ρ iP))
independent-roles ρ = refl

regardless-of-choice : RoundTrip (stay-despite no-matter
  (nominal-ever which-book present-simple (object-site direct (pro sheP) (object-gap chooseV))))
  (ever-order initial-ever will-present plain-main) "No matter which book she chooses, I will stay."
regardless-of-choice = refl , refl

whenever-leaving : RoundTrip (with-ever john sleep nothing suffix-ever
  (adverbial-ever timeAdv mary present-simple leave)) (ever-order integrated-ever present-simple plain-main)
  "John sleeps whenever Mary leaves."
whenever-leaving = refl , refl

wherever-going : RoundTrip (with-ever (pro iP) (unary goV) nothing suffix-ever
  (adverbial-ever placeAdv (pro heP) present-simple (unary goV))) (ever-order initial-ever will-present plain-main)
  "Wherever he goes, I will go."
wherever-going = refl , refl

however-reading : RoundTrip (stay-despite suffix-ever
  (adverbial-ever wayAdv (pro sheP) present-simple reading-activity))
  (ever-order initial-ever will-present plain-main) "However she reads, I will stay."
however-reading = refl , refl

ever-ambiguity : ∀ {k} c (x : NP k) i v → ever-readings suffix-ever (adverbial-ever c x i v) ≡
  by-circumstance c ∷ concessive ∷ []
ever-ambiguity c x i v = refl

only-concessive : ∀ e → ever-readings no-matter e ≡ concessive ∷ []
only-concessive e = refl

hard-problem : EverClause
hard-problem = degree-ever problem-front refl
  (fronted-object refl (pro heP) present-simple (object-gap faceV))

persists : EverMarker → Sentence
persists m = with-ever (pro heP) (unary giveUpV) (just neverAdv) m hard-problem

however-problem-text : RoundTrip (persists suffix-ever)
  (ever-order initial-ever present-simple (positive-main refl))
  "However difficult a problem he faces, he never gives up."
however-problem-text = refl , refl

no-matter-how : RoundTrip (persists no-matter)
  (ever-order initial-ever present-simple (positive-main refl))
  "No matter how difficult a problem he faces, he never gives up."
no-matter-how = refl , refl

however-roles : ∀ ρ m → meaning ρ (persists m) ≡
  across-alternatives (degree-range problem-front) (concessive ∷ []) present-simple
    (two faceV (ρ heP) problemE) (frequency-of neverAdv (one giveUpV (ρ heP)))
however-roles ρ suffix-ever = refl
however-roles ρ no-matter = refl

however-adjective : RoundTrip (stay-despite suffix-ever
  (degree-ever (howAdj difficultAdj) refl (adjectival-predicate (pro itP) present)))
  (ever-order initial-ever will-present plain-main) "However difficult it is, I will stay."
however-adjective = refl , refl

however-adverb : RoundTrip (with-ever (pro sheP) (unary giveUpV) (just neverAdv)
  suffix-ever (degree-ever (howAdv carefullyAdv) refl careful-body))
  (ever-order initial-ever present-simple (positive-main refl)) "However carefully she reads, she never gives up."
however-adverb = refl , refl

no-free-inner-agreement : known-rejection (parse "Whoever come first wins.") ≡ true
no-free-inner-agreement = refl

no-free-outer-agreement : known-rejection (parse "Whoever comes first win.") ≡ true
no-free-outer-agreement = refl

no-free-plural-is : known-rejection (parse "Whichever books Mary chooses is red.") ≡ true
no-free-plural-is = refl

no-free-resumption : known-rejection (parse "I will read whatever Mary recommends it.") ≡ true
no-free-resumption = refl

no-free-inversion : known-rejection (parse "I will read whatever does Mary recommend.") ≡ true
no-free-inversion = refl

no-whichever-article : known-rejection (parse "I will read whichever a book Mary chooses.") ≡ true
no-whichever-article = refl

no-nominal-no-matter : known-rejection (parse "I will examine no matter what Mary recommends.") ≡ true
no-nominal-no-matter = refl

no-ever-main-gap : known-rejection (parse "Whatever happens, Mary examines.") ≡ true
no-ever-main-gap = refl

no-adverbial-object-gap : known-rejection (parse "Whenever Mary examines, John leaves.") ≡ true
no-adverbial-object-gap = refl

no-ever-comma : known-rejection (parse "Whatever happens I will stay.") ≡ true
no-ever-comma = refl

no-degree-resumption : known-rejection (parse "However difficult a problem he faces it, he never gives up.") ≡ true
no-degree-resumption = refl

no-however-inversion : known-rejection (parse "However difficult a problem does he face, he never gives up.") ≡ true
no-however-inversion = refl

-- Speech reports preserve the boundary between narrator and speaker.
said-happy : Sentence
said-happy = direct-speech mary (report-say nothing)
  (quote-statement (pro iP) present-simple (copular happyA)) refl

said-happy-text : RoundTrip said-happy (quote-form past straight-quotes) "Mary said, \"I am happy.\""
said-happy-text = refl , refl

said-happy-short : ShortPair (written said-happy (quote-form past curly-quotes)
  (unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ attach-aux curly ∷ []))
  "Mary said, “I’m happy.”" "Mary said, “I am happy.”"
said-happy-short = refl , (refl , (refl , refl))

said-indirect : DeclarativeMarker → Inflection → Sentence
said-indirect m i = mary does (declarative-clause sayV m (pro sheP) i (copular happyA))

said-that : RoundTrip (said-indirect thatC past-simple) past-affirmative "Mary said that she was happy."
said-that = refl , refl

said-zero : RoundTrip (said-indirect zeroC past-simple) past-affirmative "Mary said she was happy."
said-zero = refl , refl

said-still : RoundTrip (said-indirect thatC present-simple) past-affirmative "Mary said that she is happy."
said-still = refl , refl

said-speaker : ∀ ρ → meaning ρ said-happy ≡
  quotation-of (report-say nothing) maryE nothing (assertion present-simple) (property happyA maryE)
said-speaker ρ = refl

-- The same content follows only under an appropriate resolution of she.
said-reference : ∀ ρ → ρ sheP ≡ maryE → meaning ρ (said-indirect zeroC past-simple) ≡
  reported sayV maryE past-simple (property happyA maryE)
said-reference ρ eq rewrite eq = refl

possible-backshift : sources past past-simple ≡ source backshift present-simple ∷ source retained past-simple ∷ []
possible-backshift = refl

retaining-present : sources past present-simple ≡ source still-current present-simple ∷ []
retaining-present = refl

possible-would : sources past would-simple ≡ source backshift will-present ∷ source retained would-simple ∷ []
possible-would = refl

addressed : Pronoun → Sentence
addressed p = direct-speech mary (report-say (just john))
  (quote-statement (pro iP) present-simple (transitive seeV (pro p))) refl

addressed-text : TwoReadings "Mary said to John, \"I see you.\""
  (analysis (addressed youSgP) (quote-form past straight-quotes))
  (analysis (addressed youPlP) (quote-form past straight-quotes))
addressed-text = refl , (refl , refl)

addressed-roles : ∀ ρ → meaning ρ (addressed youSgP) ≡
  quotation-of (report-say (just john)) maryE (just johnE) (assertion present-simple) (two seeV maryE johnE)
addressed-roles ρ = refl

said-location : RoundTrip (direct-speech mary (report-say nothing)
  (quote-statement (pro iP) present-simple (timed (located hereAdv) nowAdv)) refl)
  (quote-form past straight-quotes) "Mary said, \"I am here now.\""
said-location = refl , refl

-- Here can also modify an otherwise complete VP.
quoted-sighting : Pronoun → Sentence
quoted-sighting p = direct-speech mary (report-say (just john))
  (quote-statement (pro iP) present-simple
    (timed (situated (transitive seeV (pro p)) hereAdv) nowAdv)) refl

quoted-sighting-text : TwoReadings "Mary said to John, \"I see you here now.\""
  (analysis (quoted-sighting youSgP) (quote-form past straight-quotes))
  (analysis (quoted-sighting youPlP) (quote-form past straight-quotes))
quoted-sighting-text = refl , (refl , refl)

quoted-sighting-roles : ∀ ρ → meaning ρ (quoted-sighting youSgP) ≡
  quotation-of (report-say (just john)) maryE (just johnE) (assertion present-simple)
    (at-time nowAdv (at-place hereAdv (two seeV maryE johnE)))
quoted-sighting-roles ρ = refl

-- Then can time the report or the reported state.
said-there : TwoReadings "Mary said that she was there then."
  (analysis (mary does (timed (that-clause sayV (pro sheP) past-simple (located thereAdv)) thenAdv)) past-affirmative)
  (analysis (mary does (that-clause sayV (pro sheP) past-simple
    (timed (located (reported-place changed hereAdv)) (reported-time changed nowAdv)))) past-affirmative)
said-there = refl , (refl , refl)

same-site-later : (reported-place shared hereAdv ≡ hereAdv) × (reported-time changed nowAdv ≡ thenAdv)
same-site-later = refl , refl

asked-direct : RoundTrip (direct-speech mary (report-ask nothing) (quote-polar john past-simple leave) refl)
  (quote-form past straight-quotes) "Mary asked, \"Did John leave?\""
asked-direct = refl , refl

asked-indirect : RoundTrip (mary does (polar-clause askV whether john past-perfect leave))
  past-affirmative "Mary asked whether John had left."
asked-indirect = refl , refl

asked-content : ∀ ρ → meaning ρ (mary does (polar-clause askV whether john past-perfect leave)) ≡
  inquiry askV maryE past-perfect (one leaveV johnE)
asked-content ρ = refl

asked-quoted-content : ∀ ρ →
  meaning ρ (direct-speech mary (report-ask nothing) (quote-polar john past-simple leave) refl) ≡
  quotation-of (report-ask nothing) maryE nothing (polar-question past-simple) (one leaveV johnE)
asked-quoted-content ρ = refl

asked-if : RoundTrip (mary does (polar-clause askV ifQ john past-simple leave))
  past-affirmative "Mary asked if John left."
asked-if = refl , refl

earlier-question : sources past past-perfect ≡
  source backshift now-perfect ∷ source backshift past-simple ∷ source retained past-perfect ∷ []
earlier-question = refl

asked-wh : RoundTrip (direct-speech mary (report-ask nothing)
  (quote-wh which-book past-simple (object-site direct john read-gap)) refl)
  (quote-form past straight-quotes) "Mary asked, \"Which book did John read?\""
asked-wh = refl , refl

asked-wh-indirect : RoundTrip (mary does (wh-clause askV which-book past-perfect (object-site direct john read-gap)))
  past-affirmative "Mary asked which book John had read."
asked-wh-indirect = refl , refl

told-direct : Sentence
told-direct = direct-speech mary (report-tell john) (quote-command plain-command leave period) refl

told-direct-text : RoundTrip told-direct (quote-form past straight-quotes) "Mary told John, \"Leave.\""
told-direct-text = refl , refl

told-indirect : RoundTrip (mary tells john to leave) past-affirmative "Mary told John to leave."
told-indirect = refl , refl

told-direct-actor : ∀ ρ → meaning ρ told-direct ≡
  quotation-of (report-tell john) maryE (just johnE) (directive plain-command) (one leaveV johnE)
told-direct-actor ρ = refl

told-indirect-actor : ∀ ρ → meaning ρ (mary tells john to leave) ≡ oc tellV maryE johnE (one leaveV johnE)
told-indirect-actor ρ = refl

asked-please : RoundTrip (direct-speech mary (report-ask (just john)) (quote-command please leave bang) refl)
  (quote-form past straight-quotes) "Mary asked John, \"Please leave!\""
asked-please = refl , refl

requested : RoundTrip (mary does (control-o requestV john leave)) past-affirmative "Mary asked John to leave."
requested = refl , refl

odd-speaker : Sentence
odd-speaker = direct-speech this-book (report-say nothing)
  (quote-statement (pro iP) present-simple (copular happyA)) refl

odd-speaker-text : RoundTrip odd-speaker (quote-form past straight-quotes) "This book said, \"I am happy.\""
odd-speaker-text = refl , refl

no-literal-speaker : ∀ ρ → Literal ρ odd-speaker → ⊥
no-literal-speaker ρ (() , _)

no-whether-inversion : known-rejection (parse "Mary asked whether did John leave.") ≡ true
no-whether-inversion = refl

no-indirect-wh-inversion : known-rejection (parse "Mary asked which book did John read.") ≡ true
no-indirect-wh-inversion = refl

no-quoted-question-period : known-rejection (parse "Mary asked, \"Did John leave.\"") ≡ true
no-quoted-question-period = refl

no-mixed-quotes : known-rejection (parse "Mary said, \"I am happy.”") ≡ true
no-mixed-quotes = refl

missing-quote-mark : parse "Mary said, \"I am happy\"" ≡
  rejected (stopped ("Mary" ∷ "said" ∷ "," ∷ "\"" ∷ "I" ∷ "am" ∷ "happy" ∷ []) [] quote-endmark)
missing-quote-mark = refl

no-tell-question : known-rejection (parse "Mary told John, \"Did John leave?\"") ≡ true
no-tell-question = refl

-- Calling has its own valence. Neither purpose clause has an object gap.
called-alone : RoundTrip (pro iP does (unary phoneV)) past-affirmative "I called."
called-alone = refl , refl

called-someone : RoundTrip (pro iP does (transitive phoneObjectV (pro heP))) past-affirmative "I called him."
called-someone = refl , refl

called-name : RoundTrip (pro theyP does (object-nominal callV (pro heP) ben))
  present-affirmative "They call him Ben."
called-name = refl , refl

-- The demonstrative may itself be the object, or determine the noun.
phone-water : Sentence
phone-water = pro theyP does (transitive phoneObjectV (common thisD plain waterN))

call-water : TwoReadings "They call this water."
  (analysis phone-water present-affirmative)
  (analysis (pro theyP does (object-nominal callV (pro thisP) (common bareMass plain waterN))) present-affirmative)
call-water = refl , (refl , refl)

no-phone-water : ∀ ρ → Literal ρ phone-water → ⊥
no-phone-water ρ (_ , ())

party-modal : Inflection
party-modal = infl past negative (with-modal canM) simple-aspect

party-message : VP referential closed
party-message = tell-that (pro heP) thatC (pro iP) party-modal (with-prep goToV (common theD plain partyN))

party-call : Maybe (NP referential) → Sentence
party-call y = pro iP does (purpose-of (phone-head y) simple-aspect party-message)

called-to-tell : ShortPair (written (party-call nothing) past-affirmative
  (unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ contract-not ascii ∷ []))
  "I called to tell him that I couldn't go to the party."
  "I called to tell him that I could not go to the party."
called-to-tell = refl , (refl , (refl , refl))

tell-zero : RoundTrip (mary does (tell-that john zeroC (pro sheP) past-simple (copular happyA)))
  past-affirmative "Mary told John she was happy."
tell-zero = refl , refl

called-target : NP referential → Analysis
called-target y = written (party-call (just y)) past-affirmative
  (unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ contract-not ascii ∷ [])

called-him-to-tell : ShortPair (called-target (pro heP))
  "I called him to tell him that I couldn't go to the party."
  "I called him to tell him that I could not go to the party."
called-him-to-tell = refl , (refl , (refl , refl))

called-mary-to-tell : ShortPair (called-target mary)
  "I called Mary to tell him that I couldn't go to the party."
  "I called Mary to tell him that I could not go to the party."
called-mary-to-tell = refl , (refl , (refl , refl))

calling-patterns : (main-pattern (analysis (party-call nothing) past-affirmative) ≡ SV) ×
  (main-pattern (called-target (pro heP)) ≡ SVO noun-O)
calling-patterns = refl , refl

phone-implicit : ∀ ρ → meaning ρ (party-call nothing) ≡ with-purpose (one phoneV (ρ iP))
  (informed (ρ iP) (ρ heP) party-modal (pp goToV (ρ iP) partyE))
phone-implicit ρ = refl

phone-explicit : ∀ ρ → meaning ρ (party-call (just mary)) ≡ with-purpose (two phoneObjectV (ρ iP) maryE)
  (informed (ρ iP) (ρ heP) party-modal (pp goToV (ρ iP) partyE))
phone-explicit ρ = refl

-- The two occurrences of him can even denote different individuals.
by-recipient : Entity → Context
by-recipient he heP = he
by-recipient _ _ = patE

different-listeners : meaning-with-purpose (by-recipient johnE) (by-recipient benE)
  (Analysis.tree (called-target (pro heP))) ≡
  with-purpose (two phoneObjectV patE johnE) (informed patE benE party-modal (pp goToV patE partyE))
different-listeners = refl

told-to-go : RoundTrip (pro iP tells (pro heP) to (unary goV)) past-affirmative "I told him to go."
told-to-go = refl , refl

go-actor : ∀ ρ → meaning ρ (pro iP tells (pro heP) to (unary goV)) ≡
  oc tellV (ρ iP) (ρ heP) (one goV (ρ heP))
go-actor ρ = refl

no-subject-case-target : known-rejection (parse "I called he to tell him that I couldn't go to the party.") ≡ true
no-subject-case-target = refl

-- Measure phrases. An adjunct preserves both valence and the open site.
daily-reading : RoundTrip (mary does (recurring (read-book a-book) dayU))
  present-affirmative "Mary reads a book every day."
daily-reading = refl , refl

daily-roles : ∀ ρ → meaning ρ (mary does (recurring (read-book a-book) dayU)) ≡
  repeats-every dayU (two readV maryE bookE)
daily-roles ρ = refl

daily-question : RoundTrip (wh which-book (object-site direct mary (recurring read-gap dayU)))
  (ask present-simple) "Which book does Mary read every day?"
daily-question = refl , refl

every-day-np : NP referential
every-day-np = common everyD plain (unitN dayU)

day-readings : TwoReadings "Mary reads every day."
  (analysis (mary does (recurring reading-activity dayU)) present-affirmative)
  (analysis (mary does (read-book every-day-np)) present-affirmative)
day-readings = refl , (refl , refl)

daily-activity : ∀ ρ → Literal ρ (mary does (recurring reading-activity dayU))
daily-activity ρ = refl

no-literal-day-object : ∀ ρ → Literal ρ (mary does (read-book every-day-np)) → ⊥
no-literal-day-object ρ (_ , ())

three-hours : Measure temporal
three-hours = measure threeNum hourU

slept-hours : RoundTrip (john does (lasting sleep bare-span three-hours))
  past-affirmative "John slept three hours."
slept-hours = refl , refl

slept-for-hours : RoundTrip (john does (lasting sleep for-span three-hours))
  past-affirmative "John slept for three hours."
slept-for-hours = refl , refl

same-duration : ∀ ρ {k} (x : NP k) (v : VP k closed) (m : Measure temporal) →
  meaning ρ (simple x (lasting v bare-span m)) ≡ meaning ρ (simple x (lasting v for-span m))
same-duration ρ x v m = refl

daily-duration : RoundTrip (mary does (recurring (lasting (read-book a-book) for-span three-hours) dayU))
  present-affirmative "Mary reads a book for three hours every day."
daily-duration = refl , refl

weather-duration : RoundTrip (it does (lasting rain for-span (measure twoNum dayU)))
  past-affirmative "It rained for two days."
weather-duration = refl , refl

book-duration : RoundTrip (this-book does (lasting sleep bare-span three-hours))
  present-affirmative "This book sleeps three hours."
book-duration = refl , refl

no-book-duration : ∀ ρ → Literal ρ (this-book does (lasting sleep bare-span three-hours)) → ⊥
no-book-duration ρ ()

three-miles : Measure spatial
three-miles = measure threeNum mileU

walk-distance : RoundTrip (john does (over-distance walkV refl bare-span three-miles))
  past-affirmative "John walked three miles."
walk-distance = refl , refl

walk-distance-roles : ∀ ρ → meaning ρ (john does (over-distance walkV refl bare-span three-miles))
  ≡ distance-of three-miles (one walkV johnE)
walk-distance-roles ρ = refl

walk-for-distance : RoundTrip (john does (over-distance walkV refl for-span three-miles))
  past-affirmative "John walked for three miles."
walk-for-distance = refl , refl

ten-dollars : VP referential closed
ten-dollars = measure-complement costV (measure tenNum dollarU)

book-price : RoundTrip (the-book does ten-dollars) present-affirmative "The book costs ten dollars."
book-price = refl , refl

price-question : RoundTrip (the-book does (measure-complement costV (measure twoNum dollarU)))
  (question (clause present-simple)) "Does the book cost two dollars?"
price-question = refl , refl

price-roles : ∀ ρ → meaning ρ (the-book does ten-dollars) ≡
  amount-required costV bookE (measure tenNum dollarU)
price-roles ρ = refl

single-price : RoundTrip (the-book does (measure-complement costV (measure oneNum dollarU)))
  past-affirmative "The book cost one dollar."
single-price = refl , refl

price-pattern : pattern-of ten-dollars ≡ SVO measure-O
price-pattern = refl

distance-pattern : pattern-of (over-distance walkV refl bare-span three-miles) ≡ SV
distance-pattern = refl

river-width : RoundTrip (river does (extent (measure tenNum meterU) width-scale refl))
  present-affirmative "The river is ten meters wide."
river-width = refl , refl

width-roles : ∀ ρ → meaning ρ (river does (extent (measure tenNum meterU) width-scale refl)) ≡
  extent-of (measure tenNum meterU) width-scale riverE
width-roles ρ = refl

measured-age : RoundTrip (john does (extent (measure tenNum yearU) (age-scale older-age) refl))
  present-affirmative "John is ten years old."
measured-age = refl , refl

one-year-younger : RoundTrip (john does (difference (measure oneNum yearU) (age-scale younger-age) nothing))
  present-affirmative "John is one year younger."
one-year-younger = refl , refl

height-difference : RoundTrip (john does (difference (measure twoNum meterU) height-scale
  (just (clause-standard mary present)))) present-affirmative "John is two meters taller than Mary is."
height-difference = refl , refl

quantity-alone : parse-measure "three hours" ≡ quantity-phrase three-hours ∷ []
quantity-alone = refl

no-number-mismatch : known-rejection (parse "John slept three hour.") ≡ true
no-number-mismatch = refl

no-distance-sleep : known-rejection (parse "John slept three miles.") ≡ true
no-distance-sleep = refl

no-duration-object : known-rejection (parse "Mary examines three hours.") ≡ true
no-duration-object = refl

no-interval-plural : known-rejection (parse "Mary reads a book every days.") ≡ true
no-interval-plural = refl

no-empty-price : known-rejection (parse "The book costs.") ≡ true
no-empty-price = refl

no-duration-price : known-rejection (parse "The book costs ten hours.") ≡ true
no-duration-price = refl

no-temporal-width : known-rejection (parse "The river is ten years wide.") ≡ true
no-temporal-width = refl

-- Apposition and content clauses. There is one participant in the
-- matrix clause even when two nominal expressions refer to that person.
my-friend-john my-brother-john john-my-brother : NP referential
my-friend-john = apposed johnName refl (by-relation identifying iRef friendN)
my-brother-john = apposed johnName refl (by-relation added-name iRef brotherN)
john-my-brother = apposed johnName refl (by-relation added-description iRef brotherN)

live-here : VP referential closed
live-here = situated (unary liveV) hereAdv

friend-phrase : parse-np "my friend John" ≡ my-friend-john ∷ []
friend-phrase = refl

friend-lives : RoundTrip (my-friend-john does live-here) present-affirmative "My friend John lives here."
friend-lives = refl , refl

brother-lives : RoundTrip (john-my-brother does live-here) present-affirmative "John, my brother, lives here."
brother-lives = refl , refl

added-name-lives : RoundTrip (my-brother-john does live-here) present-affirmative "My brother, John, lives here."
added-name-lives = refl , refl

brother-polar : RoundTrip (john-my-brother does live-here) (question (clause present-simple))
  "Does John, my brother, live here?"
brother-polar = refl , refl

final-apposition : RoundTrip (mary does (transitive seeV john-my-brother))
  past-affirmative "Mary saw John, my brother."
final-apposition = refl , refl

medial-apposition : RoundTrip (mary does (recurring (transitive seeV john-my-brother) dayU))
  past-affirmative "Mary saw John, my brother, every day."
medial-apposition = refl , refl

friend-referent : ∀ ρ → meaning ρ (my-friend-john does live-here) ≡
  at-place hereAdv (apposition identifying johnE (related-to johnE (ρ iP) friendN) (one liveV johnE))
friend-referent ρ = refl

brother-binding : RoundTrip (john-my-brother does reflexive examineV)
  present-affirmative "John, my brother, examines himself."
brother-binding = refl , refl

brother-roles : ∀ ρ → meaning ρ (john-my-brother does reflexive examineV) ≡
  apposition added-description johnE (related-to johnE (ρ iP) brotherN) (two examineV johnE johnE)
brother-roles ρ = refl

singer-aside : RoundTrip (apposed maryName refl (by-class (modified famousA) singerN) does live-here)
  present-affirmative "Mary, a famous singer, lives here."
singer-aside = refl , refl

odd-aside : Sentence
odd-aside = apposed johnName refl (by-class plain bookN) does live-here

odd-aside-text : RoundTrip odd-aside present-affirmative "John, a book, lives here."
odd-aside-text = refl , refl

no-aside-book : ∀ ρ → Literal ρ odd-aside → ⊥
no-aside-book ρ (() , _)

-- The same surface form "left" may have an unfilled location argument.
-- A content clause cannot use the head noun to fill that argument.
departure-news location-news heard-news : NP referential
departure-news = with-content theD plain newsN (noun-clause thatC refl mary past-simple leave)
location-news = relative theD plain newsN past-simple (object-site direct mary (object-gap leavePlaceV))
heard-news = relative theD plain newsN past-simple (object-site direct mary (object-gap hearV))

news-readings : TwoReadings "The news that Mary left is good."
  (analysis (departure-news does copular goodA) present-affirmative)
  (analysis (location-news does copular goodA) present-affirmative)
news-readings = refl , (refl , refl)

news-phrase : parse-np "the news that Mary left" ≡ departure-news ∷ location-news ∷ []
news-phrase = refl

news-content : ∀ ρ → meaning ρ (departure-news does copular goodA) ≡
  noun-content-of newsE past-simple (one leaveV maryE) (property goodA newsE)
news-content ρ = refl

news-content-literal : ∀ ρ → Literal ρ (departure-news does copular goodA)
news-content-literal ρ = refl , refl

no-literal-news-location : ∀ ρ → Literal ρ (location-news does copular goodA) → ⊥
no-literal-news-location ρ ((_ , ()) , _)

news-relative : RoundTrip (heard-news does copular goodA)
  present-affirmative "The news that Mary heard is good."
news-relative = refl , refl

news-relative-roles : ∀ ρ → meaning ρ (heard-news does copular goodA) ≡
  restricted newsE past-simple (two hearV maryE newsE) (property goodA newsE)
news-relative-roles ρ = refl

heard-news-literal : ∀ ρ → Literal ρ (heard-news does copular goodA)
heard-news-literal ρ = (refl , refl) , refl

news-contact : RoundTrip
  (relativized theD plain newsN past-simple (contact direct mary (object-gap hearV)) does copular goodA)
  present-affirmative "The news Mary heard is good."
news-contact = refl , refl

news-complete : RoundTrip
  (with-content theD plain newsN (noun-clause thatC refl mary past-simple (transitive hearV (pro itP)))
    does copular goodA)
  present-affirmative "The news that Mary heard it is good."
news-complete = refl , refl

fact-arrival : (m : DeclarativeMarker) → NP referential
fact-arrival thatC = with-content theD plain factN (noun-clause thatC refl mary past-simple (unary arriveV))
fact-arrival zeroC = with-content theD plain factN (noun-clause zeroC refl mary past-simple (unary arriveV))

fact-marked : RoundTrip (fact-arrival thatC does copular goodA)
  present-affirmative "The fact that Mary arrived is good."
fact-marked = refl , refl

fact-unmarked : RoundTrip (fact-arrival zeroC does copular goodA)
  present-affirmative "The fact Mary arrived is good."
fact-unmarked = refl , refl

same-fact : ∀ ρ → meaning ρ (fact-arrival thatC does copular goodA) ≡
  meaning ρ (fact-arrival zeroC does copular goodA)
same-fact ρ = refl

fact-weather : RoundTrip (john does (mention (with-content theD plain factN (noun-clause thatC refl it past-simple rain))))
  past-affirmative "John mentioned the fact that it rained."
fact-weather = refl , refl

odd-news : Sentence
odd-news = with-content theD plain newsN (noun-clause thatC refl this-book present-simple sleep) does copular goodA

odd-news-text : RoundTrip odd-news present-affirmative "The news that this book sleeps is good."
odd-news-text = refl , refl

no-sleeping-news-subject : ∀ ρ → Literal ρ odd-news → ⊥
no-sleeping-news-subject ρ (() , _)

missing-apposition-comma : known-rejection (parse "John, my brother lives here.") ≡ true
missing-apposition-comma = refl

no-apposition-plural : known-rejection (parse "John, my brother, live here.") ≡ true
no-apposition-plural = refl

no-content-book : known-rejection (parse "The book that Mary arrived is good.") ≡ true
no-content-book = refl

no-bare-news-content : known-rejection (parse "The news Mary arrived is good.") ≡ true
no-bare-news-content = refl

no-which-content : known-rejection (parse "The news which Mary arrived is good.") ≡ true
no-which-content = refl

-- Relative clauses: supplements, predicate gaps and PP attachment.
-- Plural present and past 'read' are homographs in both uses.
readers-passed : RelativeUse → Inflection → Sentence
readers-passed restrictive i =
  relativized thePluralD plain studentN i (marked whoR (subject-site (read-book the-book))) does unary passV
readers-passed supplementary i =
  relative-np supplementary (common-head thePluralD plain studentN) i
    (nonrestrictive personal (subject-site (read-book the-book))) does unary passV

restrict-readers : TwoReadings "The students who read the book passed."
  (analysis (readers-passed restrictive present-simple) past-affirmative)
  (analysis (readers-passed restrictive past-simple) past-affirmative)
restrict-readers = refl , (refl , refl)

supplement-readers : TwoReadings "The students, who read the book, passed."
  (analysis (readers-passed supplementary present-simple) past-affirmative)
  (analysis (readers-passed supplementary past-simple) past-affirmative)
supplement-readers = refl , (refl , refl)

which-students : ∀ ρ → meaning ρ (readers-passed restrictive past-simple) ≡
  restricted studentE past-simple (two readV studentE bookE) (one passV studentE)
which-students ρ = refl

all-the-students : ∀ ρ → meaning ρ (readers-passed supplementary past-simple) ≡
  supplemental studentE past-simple (two readV studentE bookE) (one passV studentE)
all-the-students ρ = refl

known-john : NP referential
known-john = relative-np supplementary (name-head johnName) present-simple
  (objective-whom direct mary (object-gap knowObjectV))

supplement-whom : RoundTrip (known-john does live-here) present-affirmative "John, whom Mary knows, lives here."
supplement-whom = refl , refl

final-supplement : RoundTrip (mary does transitive seeV
  (relative-np supplementary (name-head johnName) present-simple (nonrestrictive personal (subject-site live-here))))
  past-affirmative "Mary saw John, who lives here."
final-supplement = refl , refl

surprising-departure : Sentence
surprising-departure = clause-relative john leave past-simple (transitive surpriseV mary)

event-which : RoundTrip surprising-departure (commenting past-simple) "John left, which surprised Mary."
event-which = refl , refl

departure-roles : ∀ ρ → meaning ρ surprising-departure ≡
  event-comment (one leaveV johnE) past-simple (two surpriseV eventE maryE)
departure-roles ρ = refl

departure-literal : ∀ ρ → Literal ρ surprising-departure
departure-literal ρ = refl , (refl , refl)

book-or-event : TwoReadings "Mary saw the book, which surprised John."
  (analysis (clause-relative mary (transitive seeV the-book) past-simple (transitive surpriseV john))
    (commenting past-simple))
  (analysis (mary does transitive seeV (relative-np supplementary (common-head theD plain bookN)
    past-simple (nonrestrictive nonpersonal (subject-site (transitive surpriseV john))))) past-affirmative)
book-or-event = refl , (refl , refl)

former-man : DeclarativeMarker → Sentence
former-man m = pro heP does copular-np (relativized theD plain manN past-simple (predicative m (pro heP)))

marked-predicate : RoundTrip (former-man thatC) (statement (clause now-negative)) "He is not the man that he was."
marked-predicate = refl , refl

unmarked-predicate : RoundTrip (former-man zeroC) (statement (clause now-negative)) "He is not the man he was."
unmarked-predicate = refl , refl

former-roles : ∀ ρ → meaning ρ (former-man thatC) ≡
  restricted (ρ heP) past-simple (identified-as (ρ heP) (ρ heP)) (nominal-property (ρ heP) theD plain manN)
former-roles ρ = refl

same-former-man : ∀ ρ → meaning ρ (former-man thatC) ≡ meaning ρ (former-man zeroC)
same-former-man ρ = refl

object-not-predicate : RoundTrip
  (relativized theD plain manN past-simple (contact direct (pro heP) (object-gap seeV)) does live-here)
  present-affirmative "The man he saw lives here."
object-not-predicate = refl , refl

subject-not-predicate : RoundTrip
  (relativized theD plain manN past-simple (marked thatR (subject-site (transitive seeV (pro heP)))) does live-here)
  present-affirmative "The man that saw him lives here."
subject-not-predicate = refl , refl

-- The place adjunct can modify either 'talked' or 'live(s)'.
talked-here talked-to-resident : (VP referential closed → NP referential) → Analysis
talked-here f = analysis (pro iP does situated (with-prep talkToV (f (unary liveV))) hereAdv) past-affirmative
talked-to-resident f = analysis (pro iP does with-prep talkToV (f live-here)) past-affirmative

resident-teacher : VP referential closed → NP referential
resident-teacher v = relativized theD plain teacherN present-simple (marked whoR (subject-site v))

resident-sister teachers-sister : ∀ {n} → Determiner count n → VP referential closed → NP referential
resident-sister d v = relative-np restrictive (of-head d plain sisterN (common theD plain teacherN))
  present-simple (marked whoR (subject-site v))
teachers-sister d v = of-noun d plain sisterN (resident-teacher v)

single-attachment : TwoReadings "I talked to the teacher who lives here."
  (talked-here resident-teacher) (talked-to-resident resident-teacher)
single-attachment = refl , (refl , refl)

both-attachments : parse "I talked to the sister of the teacher who lives here." ≡ analyses
  (talked-here (resident-sister theD) ∷ talked-to-resident (resident-sister theD) ∷
   talked-here (teachers-sister theD) ∷ talked-to-resident (teachers-sister theD) ∷ [])
both-attachments = refl

sisters-live : TwoReadings "I talked to the sisters of the teacher who live here."
  (talked-here (resident-sister thePluralD)) (talked-to-resident (resident-sister thePluralD))
sisters-live = refl , (refl , refl)

teacher-lives : TwoReadings "I talked to the sisters of the teacher who lives here."
  (talked-here (teachers-sister thePluralD)) (talked-to-resident (teachers-sister thePluralD))
teacher-lives = refl , (refl , refl)

sister-roles : ∀ ρ → meaning ρ (pro iP does with-prep talkToV (resident-sister theD live-here)) ≡
  nominal-link sisterE teacherE (restricted sisterE present-simple
    (at-place hereAdv (one liveV sisterE)) (pp talkToV (ρ iP) sisterE))
sister-roles ρ = refl

resident-teacher-roles : ∀ ρ → meaning ρ (pro iP does with-prep talkToV (teachers-sister theD live-here)) ≡
  restricted teacherE present-simple (at-place hereAdv (one liveV teacherE))
    (nominal-link sisterE teacherE (pp talkToV (ρ iP) sisterE))
resident-teacher-roles ρ = refl

fronted-house stranded-house roof-house : Sentence
fronted-house = relativized theD plain houseN present-simple (fronted-pp nonpersonal liveInV simple-path john)
  does copular oldA
stranded-house = relativized theD plain houseN present-simple (contact prep john (prep-gap liveInV))
  does copular oldA
roof-house = relativized theD plain houseN past-simple (fronted-pp nonpersonal standOnV (via-noun roofN) john)
  does copular oldA

moved-in : RoundTrip fronted-house present-affirmative "The house in which John lives is old."
moved-in = refl , refl

left-in : RoundTrip stranded-house present-affirmative "The house John lives in is old."
left-in = refl , refl

same-house : ∀ ρ → meaning ρ fronted-house ≡ meaning ρ stranded-house
same-house ρ = refl

moved-roof : RoundTrip roof-house present-affirmative "The house on the roof of which John stood is old."
moved-roof = refl , refl

stood-on-roof : Sentence
stood-on-roof = john does with-prep standOnV (of-noun theD plain roofN (common theD plain houseN))

unmoved-roof : RoundTrip stood-on-roof past-affirmative "John stood on the roof of the house."
unmoved-roof = refl , refl

same-roof : ∀ ρ → meaning ρ roof-house ≡ restricted houseE past-simple
  (meaning ρ stood-on-roof) (property oldA houseE)
same-roof ρ = refl

possessive-relative : RoundTrip
  (relativized theD plain manN present-simple (whose-subject singular brotherN live-here)
    does copular-np (common aD plain teacherN))
  present-affirmative "The man whose brother lives here is a teacher."
possessive-relative = refl , refl

local-relative : RoundTrip
  (relativized theD plain houseN present-simple (adverb-relative whereR john (unary liveV)) does copular oldA)
  present-affirmative "The house where John lives is old."
local-relative = refl , refl

temporal-relative : RoundTrip
  (relativized theD plain (unitN dayU) past-simple (adverb-relative whenR mary arrive) does copular goodA)
  past-affirmative "The day when Mary arrived was good."
temporal-relative = refl , refl

odd-time : Sentence
odd-time = relativized theD plain houseN present-simple (adverb-relative whenR john (unary liveV)) does copular oldA

odd-time-syntax : RoundTrip odd-time present-affirmative "The house when John lives is old."
odd-time-syntax = refl , refl

no-literal-house-time : ∀ ρ → Literal ρ odd-time → ⊥
no-literal-house-time ρ ((() , _) , _)

reject-supplement-zero : known-rejection (parse "John, Mary knows, lives here.") ≡ true
reject-supplement-zero = refl

reject-supplement-that : known-rejection (parse "John, that Mary knows, lives here.") ≡ true
reject-supplement-that = refl

reject-missing-relative-comma : known-rejection (parse "John, who lives here is a teacher.") ≡ true
reject-missing-relative-comma = refl

reject-subject-whom : known-rejection (parse "John, whom lives here, is a teacher.") ≡ true
reject-subject-whom = refl

reject-pp-that : known-rejection (parse "The house in that John lives is old.") ≡ true
reject-pp-that = refl

reject-pp-zero : known-rejection (parse "The house in John lives is old.") ≡ true
reject-pp-zero = refl

reject-doubled-in : known-rejection (parse "The house in which John lives in is old.") ≡ true
reject-doubled-in = refl

reject-roof-that : known-rejection (parse "The house on the roof of that John stood is old.") ≡ true
reject-roof-that = refl

reject-relative-subject-zero : known-rejection (parse "The man lives here is a teacher.") ≡ true
reject-relative-subject-zero = refl

reject-filled-predicate : known-rejection (parse "The man that he was happy is a teacher.") ≡ true
reject-filled-predicate = refl

reject-wrong-pp : known-rejection (parse "The house on which John lives is old.") ≡ true
reject-wrong-pp = refl

reject-event-plural : known-rejection (parse "John left, which surprise Mary.") ≡ true
reject-event-plural = refl

-- Lexical linking verbs share the subject with the complement. The
-- other frame of look takes a PP whose object can be questioned.
become-teacher look-happy look-at-john : VP referential closed
become-teacher = link-nominal becomeV refl (common aD plain teacherN)
look-happy = link-adjective lookV refl happyA
look-at-john = with-prep lookAtV john

became-teacher : RoundTrip (mary does become-teacher) past-affirmative "Mary became a teacher."
became-teacher = refl , refl

became-happy : RoundTrip (mary does link-adjective becomeV refl happyA) past-affirmative "Mary became happy."
became-happy = refl , refl

looks-happy : RoundTrip (mary does look-happy) present-affirmative "Mary looks happy."
looks-happy = refl , refl

looks-at-john : RoundTrip (mary does look-at-john) present-affirmative "Mary looks at John."
looks-at-john = refl , refl

link-patterns :
  (main-pattern (analysis (mary does become-teacher) past-affirmative) ≡ SVC noun-C) ×
  (main-pattern (analysis (mary does look-happy) present-affirmative) ≡ SVC adjective-C) ×
  (main-pattern (analysis (mary does look-at-john) present-affirmative) ≡ SV)
link-patterns = refl , (refl , refl)

teacher-change : ∀ ρ → meaning ρ (mary does become-teacher) ≡
  ascription change-of-state (nominal-property maryE aD plain teacherN)
teacher-change ρ = refl

happy-change : ∀ ρ → meaning ρ (mary does link-adjective becomeV refl happyA) ≡
  ascription change-of-state (meaning ρ (mary does copular happyA))
happy-change ρ = refl

happy-appearance : ∀ ρ → meaning ρ (mary does look-happy) ≡
  ascription appearance (meaning ρ (mary does copular happyA))
happy-appearance ρ = refl

look-target : ∀ ρ → meaning ρ (mary does look-at-john) ≡ pp lookAtV maryE johnE
look-target ρ = refl

literal-links : ∀ ρ → Literal ρ (mary does become-teacher) × Literal ρ (mary does look-happy) ×
  Literal ρ (mary does look-at-john)
literal-links ρ = refl , (refl , (refl , refl))

odd-teacher : RoundTrip (this-book does become-teacher) past-affirmative "This book became a teacher."
odd-teacher = refl , refl

no-book-teacher : ∀ ρ → Literal ρ (this-book does become-teacher) → ⊥
no-book-teacher ρ ()

did-become : RoundTrip (mary does become-teacher) (question (clause past-simple))
  "Did Mary become a teacher?"
did-become = refl , refl

has-become : RoundTrip (mary does become-teacher) (statement (clause now-perfect))
  "Mary has become a teacher."
has-become = refl , refl

is-becoming : RoundTrip (mary does become-teacher) (statement (clause now-progressive))
  "Mary is becoming a teacher."
is-becoming = refl , refl

does-look : RoundTrip (mary does look-happy) (question (clause present-simple)) "Does Mary look happy?"
does-look = refl , refl

does-not-look : RoundTrip (mary does look-happy) (statement (clause now-negative)) "Mary does not look happy."
does-not-look = refl , refl

look-question : Sentence
look-question = wh who (object-site prep mary (prep-gap lookAtV))

who-look-at : RoundTrip look-question (ask present-simple) "Who does Mary look at?"
who-look-at = refl , refl

who-looking-at : RoundTrip look-question (ask now-progressive) "Who is Mary looking at?"
who-looking-at = refl , refl

look-question-pattern : main-pattern (analysis look-question (ask present-simple)) ≡ SV
look-question-pattern = refl

look-without-at : parse "Mary looks John." ≡
  rejected (stopped ("Mary" ∷ "looks" ∷ []) ("John" ∷ []) (link-complement lookV))
look-without-at = refl

look-without-target : parse "Mary looks at." ≡
  rejected (stopped ("Mary" ∷ "looks" ∷ "at" ∷ []) [] required-object)
look-without-target = refl

missing-become-complement : parse "Mary became." ≡
  rejected (stopped ("Mary" ∷ "became" ∷ []) [] (link-complement becomeV))
missing-become-complement = refl

no-direct-look-nominal : known-rejection (parse "Mary looks a teacher.") ≡ true
no-direct-look-nominal = refl

no-finite-look-after-do : known-rejection (parse "Does Mary looks happy?") ≡ true
no-finite-look-after-do = refl

no-past-after-did : known-rejection (parse "Did Mary became a teacher?") ≡ true
no-past-after-did = refl

-- Adverbial questions keep all the arguments of the local predicate.
-- The finite layout, not the question word, determines inversion.
residence arrival-time departure-reason reading-manner sleep-duration walking-distance : AdverbBody
residence = adverb-site whereQ john (unary liveV) refl
arrival-time = adverb-site whenQ mary arrive refl
departure-reason = adverb-site whyQ john leave refl
reading-manner = adverb-site howQ mary (read-book this-book) refl
sleep-duration = adverb-site howLongQ john sleep refl
walking-distance = adverb-site howFarQ john (unary walkV) refl

where-live : RoundTrip (adverbial-question residence) (ask-adverb present-simple) "Where does John live?"
where-live = refl , refl

know-where : RoundTrip (pro iP does adverb-clause knowV present-simple residence)
  present-affirmative "I know where John lives."
know-where = refl , refl

ask-know-where : RoundTrip (mary does adverb-clause knowV present-simple residence)
  (question (clause present-simple)) "Does Mary know where John lives?"
ask-know-where = refl , refl

when-arrive : RoundTrip (adverbial-question arrival-time) (ask-adverb past-simple) "When did Mary arrive?"
when-arrive = refl , refl

why-leave : RoundTrip (adverbial-question departure-reason) (ask-adverb past-simple) "Why did John leave?"
why-leave = refl , refl

how-read : RoundTrip (adverbial-question reading-manner) (ask-adverb present-simple)
  "How does Mary read this book?"
how-read = refl , refl

where-read : RoundTrip (adverbial-question (adverb-site whereQ mary (read-book (common theD plain bookN)) refl))
  (ask-adverb past-simple) "Where did Mary read the book?"
where-read = refl , refl

how-long-sleep : RoundTrip (adverbial-question sleep-duration) (ask-adverb past-simple)
  "How long did John sleep?"
how-long-sleep = refl , refl

how-long-rain : RoundTrip (adverbial-question (adverb-site howLongQ it rain refl))
  (ask-adverb (infl present positive no-modal perfect-progressive)) "How long has it been raining?"
how-long-rain = refl , refl

how-long-walk : RoundTrip (adverbial-question (adverb-site howLongQ john (unary walkV) refl))
  (ask-adverb past-simple) "How long did John walk?"
how-long-walk = refl , refl

how-far-walk : RoundTrip (adverbial-question walking-distance) (ask-adverb past-simple)
  "How far did John walk?"
how-far-walk = refl , refl

know-distance : RoundTrip (pro iP does adverb-clause knowV past-simple walking-distance)
  present-affirmative "I know how far John walked."
know-distance = refl , refl

where-be : RoundTrip (adverbial-question (be-site whereQ refl john))
  (ask-adverb present-simple) "Where is John?"
where-be = refl , refl

where-be-indirect : RoundTrip (pro iP does adverb-clause knowV present-simple (be-site whereQ refl john))
  present-affirmative "I know where John is."
where-be-indirect = refl , refl

short-where : ShortPair (written (adverbial-question (be-site whereQ refl john))
  (ask-adverb present-simple) (attach-aux ascii ∷ [])) "Where's John?" "Where is John?"
short-where = refl , (refl , (refl , refl))

negative-why : ShortPair (written (adverbial-question departure-reason)
  (ask-adverb (infl past negative no-modal simple-aspect)) (unchanged ∷ inverted-negative ascii ∷ []))
  "Why didn't John leave?" "Why did John not leave?"
negative-why = refl , (refl , (refl , refl))

quoted-where : RoundTrip (direct-speech mary (report-ask nothing) (quote-adverb present-simple residence) refl)
  (quote-form past straight-quotes) "Mary asked, \"Where does John live?\""
quoted-where = refl , refl

reported-where : RoundTrip (mary does adverb-clause askV past-simple residence)
  past-affirmative "Mary asked where John lived."
reported-where = refl , refl

same-adverb-content : ∀ ρ x c i b →
  meaning ρ (x does adverb-clause c i b) ≡
  add-modifiers (denote ρ x) (inquiry c (entity ρ x) i
    (ClauseMeaning.proposition (interpret ρ (adverbial-question b) (ask-adverb i))))
same-adverb-content ρ x c i b = refl

place-question-roles : ∀ ρ → meaning ρ (adverbial-question residence) ≡ asked-about whereQ (one liveV johnE)
place-question-roles ρ = refl

place-predicate-roles : ∀ ρ → meaning ρ (adverbial-question (be-site whereQ refl john)) ≡ asked-predicate whereQ johnE
place-predicate-roles ρ = refl

distance-question-roles : ∀ ρ → meaning ρ (adverbial-question walking-distance) ≡
  asked-about howFarQ (one walkV johnE)
distance-question-roles ρ = refl

duration-question-roles : ∀ ρ → meaning ρ (adverbial-question (adverb-site howLongQ john (unary walkV) refl)) ≡
  asked-about howLongQ (one walkV johnE)
duration-question-roles ρ = refl

adverbial-patterns :
  (main-pattern (analysis (adverbial-question reading-manner) (ask-adverb present-simple)) ≡ SVO noun-O) ×
  (main-pattern (analysis (pro iP does adverb-clause knowV present-simple residence) present-affirmative) ≡ SVO question-O)
adverbial-patterns = refl , refl

literal-distance : ∀ ρ → Literal ρ (adverbial-question walking-distance)
literal-distance ρ = refl

odd-duration-question : RoundTrip (adverbial-question (adverb-site howLongQ this-book sleep refl))
  (ask-adverb past-simple) "How long did this book sleep?"
odd-duration-question = refl , refl

no-sleeping-book-question : ∀ ρ → Literal ρ (adverbial-question (adverb-site howLongQ this-book sleep refl)) → ⊥
no-sleeping-book-question ρ ()

missing-where-inversion : parse "Where John lives?" ≡
  rejected (stopped ("Where" ∷ []) ("John" ∷ "lives" ∷ []) adverb-order)
missing-where-inversion = refl

extra-where-inversion : parse "I know where does John live." ≡
  rejected (stopped ("I" ∷ "know" ∷ "where" ∷ []) ("does" ∷ "John" ∷ "live" ∷ []) embedded-order)
extra-where-inversion = refl

no-sleep-distance : parse "How far did John sleep?" ≡
  rejected (stopped ("How" ∷ "far" ∷ "did" ∷ "John" ∷ "sleep" ∷ []) [] (adverb-conflict howFarQ))
no-sleep-distance = refl

no-duration-twice : known-rejection (parse "How long did John sleep three hours?") ≡ true
no-duration-twice = refl

no-adverb-object-gap : known-rejection (parse "How long did Mary examine?") ≡ true
no-adverb-object-gap = refl

no-double-adverb-inversion : known-rejection (parse "Does Mary know where does John live?") ≡ true
no-double-adverb-inversion = refl

-- Questions with whose, objective whom and fronted prepositional phrases.

book-owner : WhBody
book-owner = wh-site (whose singular plain bookN) mary-read

whose-object : RoundTrip (wh-query book-owner) (ask past-simple) "Whose book did Mary read?"
whose-object = refl , refl

whose-modified : RoundTrip (wh-query (wh-site (whose plural (modified oldA) bookN) mary-read))
  (ask past-simple) "Whose old books did Mary read?"
whose-modified = refl , refl

whose-plural-subject : RoundTrip (wh-query (wh-site (whose plural plain brotherN) (subject-site live-here)))
  (ask present-simple) "Whose brothers live here?"
whose-plural-subject = refl , refl

embedded-owner : RoundTrip (pro iP does wh-complement knowV past-simple book-owner)
  present-affirmative "I know whose book Mary read."
embedded-owner = refl , refl

question-owner-roles : ∀ ρ → meaning ρ (wh-query book-owner) ≡
  queried who (nominal-link bookE personE (two readV maryE bookE))
question-owner-roles ρ = refl

literal-question-owner : ∀ ρ → Literal ρ (wh-query book-owner)
literal-question-owner ρ = refl , refl

owner-relative : Sentence
owner-relative = relativized theD plain manN past-simple (whose-relative singular plain bookN mary-read)
  does copular-np (common aD plain teacherN)

relative-possessor : RoundTrip owner-relative present-affirmative "The man whose book Mary read is a teacher."
relative-possessor = refl , refl

relative-owner-roles : ∀ ρ → meaning ρ owner-relative ≡
  restricted manE past-simple (nominal-link bookE manE (two readV maryE bookE))
    (nominal-property manE aD plain teacherN)
relative-owner-roles ρ = refl

supplement-owner : RoundTrip
  (relative-np supplementary (name-head johnName) past-simple (whose-relative singular plain bookN mary-read)
   does live-here) present-affirmative "John, whose book Mary read, lives here."
supplement-owner = refl , refl

relative-possessor-after-prep : RoundTrip
  (relativized theD plain manN past-simple (whose-relative singular plain brotherN
    (object-site prep mary talk-to-gap)) does copular-np (common aD plain teacherN))
  present-affirmative "The man whose brother Mary talked to is a teacher."
relative-possessor-after-prep = refl , refl

to-whom : WhBody
to-whom = pp-site talkToV simple-path (simple-wh who) mary

stranded-who stranded-whom : Sentence
stranded-who = wh who (object-site prep mary talk-to-gap)
stranded-whom = wh-query (whom-site prep mary talk-to-gap)

ask-fronted : RoundTrip (wh-query to-whom) (ask past-simple) "To whom did Mary talk?"
ask-fronted = refl , refl

ask-stranded : RoundTrip stranded-who (ask past-simple) "Who did Mary talk to?"
ask-stranded = refl , refl

ask-stranded-formal : RoundTrip stranded-whom (ask past-simple) "Whom did Mary talk to?"
ask-stranded-formal = refl , refl

objective-question : RoundTrip (wh-query (whom-site direct john (object-gap seeV)))
  (ask past-simple) "Whom did John see?"
objective-question = refl , refl

ask-fronted-owner : RoundTrip (wh-query (pp-site talkToV simple-path (whose singular plain brotherN) mary))
  (ask past-simple) "To whose brother did Mary talk?"
ask-fronted-owner = refl , refl

ask-stranded-owner : RoundTrip (wh-query (wh-site (whose singular plain brotherN)
  (object-site prep mary talk-to-gap))) (ask past-simple) "Whose brother did Mary talk to?"
ask-stranded-owner = refl , refl

ask-fronted-which : RoundTrip (wh-query (pp-site liveInV simple-path (simple-wh (which singular plain houseN)) john))
  (ask present-simple) "In which house does John live?"
ask-fronted-which = refl , refl

ask-fronted-of : RoundTrip (wh-query (pp-site standOnV (via-noun roofN) (simple-wh (which singular plain houseN)) john))
  (ask past-simple) "On the roof of which house did John stand?"
ask-fronted-of = refl , refl

question-roof-roles : ∀ ρ →
  meaning ρ (wh-query (pp-site standOnV (via-noun roofN) (simple-wh (which singular plain houseN)) john)) ≡
    queried (which singular plain houseN) (meaning ρ stood-on-roof)
question-roof-roles ρ = refl

ask-fronted-what : RoundTrip (wh-query (pp-site lookAtV simple-path (simple-wh what) mary))
  (ask past-simple) "At what did Mary look?"
ask-fronted-what = refl , refl

embedded-pp : RoundTrip (pro iP does wh-complement knowV past-simple to-whom)
  present-affirmative "I know to whom Mary talked."
embedded-pp = refl , refl

quoted-pp : RoundTrip (direct-speech john (report-ask nothing) (quote-query past-simple to-whom) refl)
  (quote-form past straight-quotes) "John asked, \"To whom did Mary talk?\""
quoted-pp = refl , refl

negative-pp : ShortPair (written (wh-query to-whom) (ask (infl past negative no-modal simple-aspect))
  (unchanged ∷ unchanged ∷ inverted-negative ascii ∷ [])) "To whom didn't Mary talk?" "To whom did Mary not talk?"
negative-pp = refl , (refl , (refl , refl))

same-prep-question : ∀ ρ v w x →
  meaning ρ (wh-query (pp-site v simple-path w x)) ≡
  meaning ρ (wh-query (wh-site w (object-site prep x (prep-gap v))))
same-prep-question ρ v w x = refl

same-objective-question : ∀ ρ {k g} (e : NonSubject g) (x : NP k) (v : VP k g) →
  meaning ρ (wh-query (whom-site e x v)) ≡ meaning ρ (wh who (object-site e x v))
same-objective-question ρ e x v = refl

talk-question-roles : ∀ ρ → meaning ρ (wh-query to-whom) ≡ queried who (pp talkToV maryE personE)
talk-question-roles ρ = refl

talk-question-pattern : main-pattern (analysis (wh-query to-whom) (ask past-simple)) ≡ SV
talk-question-pattern = refl

sleeping-owner-book : Sentence
sleeping-owner-book = wh-query (wh-site (whose singular plain bookN) (subject-site sleep))

odd-owner-question : RoundTrip sleeping-owner-book (ask present-simple) "Whose book sleeps?"
odd-owner-question = refl , refl

no-book-sleeper : ∀ ρ → Literal ρ sleeping-owner-book → ⊥
no-book-sleeper ρ ()

no-owner-mismatch : known-rejection (parse "Whose brothers lives here?") ≡ true
no-owner-mismatch = refl

no-owner-resumptive : known-rejection (parse "Whose book did Mary read it?") ≡ true
no-owner-resumptive = refl

no-relative-owner-resumptive : known-rejection (parse "The man whose book Mary read it is a teacher.") ≡ true
no-relative-owner-resumptive = refl

no-whom-subject : parse "Whom lives here?" ≡
  rejected (stopped ("Whom" ∷ []) ("lives" ∷ "here" ∷ []) whom-subject)
no-whom-subject = refl

formal-prep-object : parse "To who did Mary talk?" ≡
  rejected (stopped ("To" ∷ []) ("who" ∷ "did" ∷ "Mary" ∷ "talk" ∷ []) prep-question-np)
formal-prep-object = refl

no-prep-twice : parse "To whom did Mary talk to?" ≡
  rejected (stopped ("To" ∷ "whom" ∷ "did" ∷ "Mary" ∷ "talk" ∷ []) ("to" ∷ []) repeated-prep)
no-prep-twice = refl

no-wrong-preposition : known-rejection (parse "On whom did Mary talk?") ≡ true
no-wrong-preposition = refl

no-embedded-pp-inversion : known-rejection (parse "I know to whom did Mary talk.") ≡ true
no-embedded-pp-inversion = refl

-- Verb entries supply the same forms to distinct frames. The
-- arguments and the eligibility of a slot depend on the use.
same-paradigm : ∀ {v w} l p q →
  use-forms (licensed-use {v} l p) ≡ use-forms (licensed-use {w} l q)
same-paradigm l p q = refl

call-senses :
  (VerbFrame.sense (use-frame (licensed-use {subject-only} callL refl)) ≡ phoneSense) ×
  (VerbFrame.sense (use-frame (licensed-use {direct-np} callL refl)) ≡ phoneSense) ×
  (VerbFrame.sense (use-frame (licensed-use {object-and-nominal} callL refl)) ≡ nameSense)
call-senses = refl , (refl , refl)

call-arguments :
  (binaryFrame phoneObjectV ≡ (arg agent sentient , arg recipient animate)) ×
  (objectPredicateFrame callV ≡ (arg agent sentient , arg theme any))
call-arguments = refl , refl

only-registered-names : object-predicators noun-C ≡ makeV ∷ callV ∷ []
only-registered-names = refl

no-arrival-object : slot-status (slot direct-np arriveL) ≡ permitted → ⊥
no-arrival-object ()

no-read-name : slot-status (slot object-and-nominal readL) ≡ permitted → ⊥
no-read-name ()

read-without-object : RoundTrip (mary does reading-activity) present-affirmative "Mary reads."
read-without-object = refl , refl

read-with-object : RoundTrip (mary does read-book (pro itP)) present-affirmative "Mary reads it."
read-with-object = refl , refl

read-to-learn : Sentence
read-to-learn = mary does purpose (for-purpose (licensed-use readL refl) refl) simple-aspect (unary learnV)

read-np-to-learn : NP referential → Sentence
read-np-to-learn y = mary does purpose-of (svo-head (for-purpose (licensed-use readL refl) refl) y)
  simple-aspect (unary learnV)

purpose-sv-text : RoundTrip read-to-learn present-affirmative "Mary reads to learn."
purpose-sv-text = refl , refl

purpose-svo-text : RoundTrip (read-np-to-learn (pro itP)) present-affirmative "Mary reads it to learn."
purpose-svo-text = refl , refl

read-purpose-roles : ∀ ρ → meaning ρ read-to-learn ≡
  with-purpose (one readActivityV maryE) (one learnV maryE)
read-purpose-roles ρ = refl

-- The same subject supplies the actor even with an overt object.
purpose-object-subject : ∀ ρ x m y a v →
  meaning ρ (x does purpose-of (svo-head m y) a v) ≡
  add-modifiers (denote ρ x) (with-purpose
    (add-modifiers (denote ρ y) (two (purpose-binary m) (entity ρ x) (entity ρ y)))
    (infinitive-meaning a (read-vp ρ (ordinary (entity ρ x)) v tt)))
purpose-object-subject ρ x m y a v = refl

learn-as-modifier : Sentence
learn-as-modifier = mary does read-book (to-modified aD plain bookN (head-subject simple-aspect (unary learnV)))

learn-attachments : TwoReadings "Mary reads a book to learn."
  (analysis (read-np-to-learn a-book) present-affirmative)
  (analysis learn-as-modifier present-affirmative)
learn-attachments = refl , (refl , refl)

reader-learns : ∀ ρ → meaning ρ (read-np-to-learn a-book) ≡
  with-purpose (two readV maryE bookE) (one learnV maryE)
reader-learns ρ = refl

book-learns : ∀ ρ → meaning ρ learn-as-modifier ≡
  infinitive-restriction bookE (one learnV bookE) (two readV maryE bookE)
book-learns ρ = refl

literal-reader-learns : ∀ ρ → Literal ρ (read-np-to-learn a-book)
literal-reader-learns ρ = (refl , refl) , refl

no-literal-book-learns : ∀ ρ → Literal ρ learn-as-modifier → ⊥
no-literal-book-learns ρ (() , _)

leave-without-object : RoundTrip (tom does leave) past-affirmative "Tom left."
leave-without-object = refl , refl

office-purpose : Sentence
office-purpose = tom does purpose-of (svo-head (for-purpose (licensed-use leaveL refl) refl) his-office)
  simple-aspect (transitive seeV mary)

office-purpose-text : RoundTrip office-purpose past-affirmative "Tom left his office to see Mary."
office-purpose-text = refl , refl

office-purpose-roles : ∀ ρ → meaning ρ office-purpose ≡
  with-purpose (possession (ρ heP) officeE (two leavePlaceV tomE officeE)) (two seeV tomE maryE)
office-purpose-roles ρ = refl

reject-arrival-object : known-rejection (parse "Tom arrived it.") ≡ true
reject-arrival-object = refl

reject-read-name : known-rejection (parse "They read him Ben.") ≡ true
reject-read-name = refl

reject-purpose-actor : known-rejection (parse "Mary read it to examine himself.") ≡ true
reject-purpose-actor = refl

-- Separable particles and selected prepositions.
pickup : Binary
pickup = phrasal pickUpV

particle-before : RoundTrip (mary does particle-first pickUpV the-book refl)
  past-affirmative "Mary picked up the book."
particle-before = refl , refl

particle-after : RoundTrip (mary does transitive pickup the-book)
  past-affirmative "Mary picked the book up."
particle-after = refl , refl

particle-order-roles : ∀ ρ v x y ok →
  meaning ρ (x does particle-first v y ok) ≡ meaning ρ (x does transitive (phrasal v) y)
particle-order-roles ρ v x y ok = refl

particle-personal : RoundTrip (mary does transitive pickup (pro itP))
  past-affirmative "Mary picked it up."
particle-personal = refl , refl

particle-demonstrative : RoundTrip (mary does particle-first pickUpV (pro thisP) refl)
  past-affirmative "Mary picked up this."
particle-demonstrative = refl , refl

particle-reflexive : RoundTrip (mary does reflexive pickup) past-affirmative "Mary picked herself up."
particle-reflexive = refl , refl

particle-on : RoundTrip (mary does particle-first turnOnV (common theD plain computerN) refl)
  past-affirmative "Mary turned on the computer."
particle-on = refl , refl

particle-off : RoundTrip (mary does transitive (phrasal turnOffV) (pro itP))
  (statement (clause now-perfect)) "Mary has turned it off."
particle-off = refl , refl

selected-at : RoundTrip (mary does with-prep lookAtV (pro itP)) past-affirmative "Mary looked at it."
selected-at = refl , refl

particle-patterns :
  (main-pattern (analysis (mary does particle-first pickUpV the-book refl) past-affirmative) ≡ SVO noun-O) ×
  (main-pattern (analysis (mary does transitive pickup the-book) past-affirmative) ≡ SVO noun-O) ×
  (main-pattern (analysis (mary does with-prep lookAtV the-book) past-affirmative) ≡ SV)
particle-patterns = refl , (refl , refl)

particle-passive : RoundTrip (the-book does passive-by pickup mary)
  past-affirmative "The book was picked up by Mary."
particle-passive = refl , refl

at-passive : RoundTrip (the-book does passive-prep lookAtV refl (by-agent mary))
  past-affirmative "The book was looked at by Mary."
at-passive = refl , refl

to-passive : RoundTrip (john does passive-prep talkToV refl implicit-agent)
  past-affirmative "John was talked to."
to-passive = refl , refl

prep-promotion : ∀ ρ v ok x y →
  meaning ρ (x does with-prep v y) ≡ meaning ρ (y does passive-prep v ok (by-agent x))
prep-promotion ρ v ok x y = refl

particle-question : RoundTrip (wh which-book (object-site direct mary (object-gap pickup)))
  (ask past-simple) "Which book did Mary pick up?"
particle-question = refl , refl

fill-particle : ∀ v → fill-gap direct (pro itP) (object-gap (phrasal v)) ≡ transitive (phrasal v) (pro itP)
fill-particle v = refl

stranded-at : RoundTrip (wh which-book (object-site prep mary (prep-gap lookAtV)))
  (ask past-simple) "Which book did Mary look at?"
stranded-at = refl , refl

fronted-at : RoundTrip (wh-query (pp-site lookAtV simple-path (simple-wh which-book) mary))
  (ask past-simple) "At which book did Mary look?"
fronted-at = refl , refl

particle-relative : RoundTrip
  (relativized theD plain bookN past-simple (contact direct mary (object-gap pickup)) does copular oldA)
  present-affirmative "The book Mary picked up is old."
particle-relative = refl , refl

stranded-relative : RoundTrip
  (relativized theD plain bookN past-simple (contact prep mary (prep-gap lookAtV)) does copular oldA)
  present-affirmative "The book Mary looked at is old."
stranded-relative = refl , refl

at-relative : RoundTrip
  (relativized theD plain bookN past-simple (fronted-pp nonpersonal lookAtV simple-path mary) does copular oldA)
  present-affirmative "The book at which Mary looked is old."
at-relative = refl , refl

particle-tough : RoundTrip
  (the-book does tough-with easyA direct implicit-subject simple-aspect (object-gap pickup))
  present-affirmative "The book is easy to pick up."
particle-tough = refl , refl

literal-pickup : ∀ ρ → Literal ρ (mary does particle-first pickUpV the-book refl)
literal-pickup ρ = refl , refl

odd-pickup : RoundTrip (this-book does transitive pickup the-book)
  past-affirmative "This book picked the book up."
odd-pickup = refl , refl

no-book-agent : ∀ ρ → Literal ρ (this-book does transitive pickup the-book) → ⊥
no-book-agent ρ (() , _)

reject-after-up : parse "Mary picked up it." ≡
  rejected (stopped ("Mary" ∷ "picked" ∷ "up" ∷ []) ("it" ∷ []) (particle-order pickUpV))
reject-after-up = refl

-- Possessive her can still introduce a full noun phrase after up.
particle-possessive : RoundTrip (mary does particle-first pickUpV (possessed sheRef bookN) refl)
  past-affirmative "Mary picked up her book."
particle-possessive = refl , refl

reject-after-up-her : parse "Mary picked up her." ≡
  rejected (stopped ("Mary" ∷ "picked" ∷ "up" ∷ []) ("her" ∷ []) (particle-order pickUpV))
reject-after-up-her = refl

reject-before-at : parse "Mary looked it at." ≡
  rejected (stopped ("Mary" ∷ "looked" ∷ []) ("it" ∷ "at" ∷ []) (prep-position lookAtV))
reject-before-at = refl

reject-fronted-particle : parse "Up which book did Mary pick?" ≡
  rejected (stopped ("Up" ∷ "which" ∷ "book" ∷ "did" ∷ "Mary" ∷ []) ("pick" ∷ []) (fronted-particle pickUpV))
reject-fronted-particle = refl

reject-missing-object : known-rejection (parse "Mary picked up.") ≡ true
reject-missing-object = refl

-- Nonfinite negation has its own site, independent of the matrix clause.
lower-not : ToForm
lower-not = to-form not-to simple-aspect

try-not : Sentence
try-not = john does control-s-to tryV lower-not leave

negative-past : Inflection
negative-past = infl past negative no-modal simple-aspect

lower-negative-text : RoundTrip try-not past-affirmative "John tried not to leave."
lower-negative-text = refl , refl

upper-negative-text : RoundTrip (john tries-to leave) (statement (clause negative-past))
  "John did not try to leave."
upper-negative-text = refl , refl

both-negative-text : RoundTrip try-not (statement (clause negative-past)) "John did not try not to leave."
both-negative-text = refl , refl

lower-negative-scope : ∀ ρ → interpret ρ try-not past-affirmative ≡
  clause-meaning declarative past-simple (sc tryV johnE (negated-event (one leaveV johnE)))
lower-negative-scope ρ = refl

upper-negative-scope : ∀ ρ → interpret ρ (john tries-to leave) (statement (clause negative-past)) ≡
  clause-meaning declarative negative-past (sc tryV johnE (one leaveV johnE))
upper-negative-scope ρ = refl

different-negations : ∀ ρ → interpret ρ try-not past-affirmative ≡
  interpret ρ (john tries-to leave) (statement (clause negative-past)) → ⊥
different-negations ρ ()

split-negative-text : RoundTrip (john does control-s-to tryV (to-form to-not simple-aspect) leave)
  past-affirmative "John tried to not leave."
split-negative-text = refl , refl

same-negative-meaning : ∀ a p → marked-meaning (to-form not-to a) p ≡ marked-meaning (to-form to-not a) p
same-negative-meaning a p = refl

negative-perfect-text : RoundTrip (john does raise-s-to seemV (to-form not-to perfect) leave)
  present-affirmative "John seems not to have left."
negative-perfect-text = refl , refl

negative-perfect-scope : ∀ ρ → meaning ρ (john does raise-s-to seemV (to-form not-to perfect) leave) ≡
  sr seemV (negated-event (aspectual perfect (one leaveV johnE)))
negative-perfect-scope ρ = refl

negative-weather : RoundTrip (it does raise-s-to seemV lower-not rain) present-affirmative "It seems not to rain."
negative-weather = refl , refl

negative-object-control : RoundTrip (john does control-o-to tellV mary lower-not self-exam)
  past-affirmative "John told Mary not to examine herself."
negative-object-control = refl , refl

negative-object-roles : ∀ ρ → meaning ρ (john does control-o-to tellV mary lower-not self-exam) ≡
  oc tellV johnE maryE (negated-event (two examineV maryE maryE))
negative-object-roles ρ = refl

negative-for : Sentence
negative-for = anticipatory-it does extrapose-s
  (delayed-infinitive difficultClause (for-subject mary) lower-not self-exam)

negative-for-text : RoundTrip negative-for present-affirmative "It is difficult for Mary not to examine herself."
negative-for-text = refl , refl

negative-for-roles : ∀ ρ → meaning ρ negative-for ≡ difficulty difficultA (negated-event (two examineV maryE maryE))
negative-for-roles ρ = refl

negative-gap : RoundTrip (wh which-book (object-site direct john (control-s-to tryV lower-not read-gap)))
  (ask past-simple) "Which book did John try not to read?"
negative-gap = refl , refl

negative-odd : RoundTrip (this-book does raise-s-to seemV lower-not sleep)
  present-affirmative "This book seems not to sleep."
negative-odd = refl , refl

negative-odd-impossible : ∀ ρ → Literal ρ (this-book does raise-s-to seemV lower-not sleep) → ⊥
negative-odd-impossible ρ ()

negative-ing-text : RoundTrip (john does controlled-ing try-ingV (ing-infl negative simple-ing) leave)
  past-affirmative "John tried not leaving."
negative-ing-text = refl , refl

negative-genitive : Sentence
negative-genitive = john does independent-ing mindV mind-overt (genitive heRef) (ing-infl negative simple-ing) leave

negative-genitive-text : RoundTrip negative-genitive present-affirmative "John minds his not leaving."
negative-genitive-text = refl , refl

negative-genitive-roles : ∀ ρ → meaning ρ negative-genitive ≡
  activity-in mindV johnE (ing-infl negative simple-ing) (one leaveV (ρ heP))
negative-genitive-roles ρ = refl

negative-ing-subject : RoundTrip
  (ing-subject (implicit-ing (ing-infl negative simple-ing) (unary readActivityV)) does clause-property funA)
  present-affirmative "Not reading is fun."
negative-ing-subject = refl , refl

missing-negative-to : parse "John tried not leave." ≡
  rejected (stopped ("John" ∷ "tried" ∷ "not" ∷ []) ("leave" ∷ []) negative-to)
missing-negative-to = refl

no-finite-negative : known-rejection (parse "John tried not to left.") ≡ true
no-finite-negative = refl

no-wrong-controller : known-rejection (parse "John told Mary not to examine himself.") ≡ true
no-wrong-controller = refl

-- The same purpose adjunct can appear in either position. In both,
-- the actor is the matrix subject, even with an intervening object.
home-purpose : Sentence
home-purpose = john does purpose-of (home-head comeHome) simple-aspect (transitive seeV mary)

home-purpose-final : RoundTrip home-purpose past-affirmative "John came home to see Mary."
home-purpose-final = refl , refl

home-purpose-first : RoundTrip home-purpose (initial-purpose past-simple) "To see Mary, John came home."
home-purpose-first = refl , refl

home-purpose-roles : ∀ ρ → meaning ρ home-purpose ≡
  with-purpose (toward-home (one comeV johnE)) (two seeV johnE maryE)
home-purpose-roles ρ = refl

purpose-placement : ∀ ρ x h a v i →
  interpret ρ (x does purpose-of h a v) (initial-purpose i) ≡
  interpret ρ (x does purpose-of h a v) (statement (clause i))
purpose-placement ρ x h a v i = refl

front-phone : Sentence
front-phone = mary does purpose-of (phone-head (just john)) simple-aspect self-exam

front-phone-text : RoundTrip front-phone (initial-purpose past-simple) "To examine herself, Mary called John."
front-phone-text = refl , refl

front-phone-roles : ∀ ρ → meaning ρ front-phone ≡
  with-purpose (two phoneObjectV maryE johnE) (two examineV maryE maryE)
front-phone-roles ρ = refl

front-no-object-binder : known-rejection (parse "To examine himself, Mary called John.") ≡ true
front-no-object-binder = refl

front-no-unfilled-gap : known-rejection (parse "To examine, John came home.") ≡ true
front-no-unfilled-gap = refl

front-no-unlicensed-host : known-rejection (parse "To see Mary, John slept.") ≡ true
front-no-unlicensed-host = refl

-- Purpose clauses. Only the infinitive shares its subject obligatorily.
leave-to-see : PurposeIntro → Polarity → Sentence
leave-to-see p q = john does purpose-vp (sv-head departure) (extended-purpose p q)
  simple-aspect (transitive seeV mary)

order-text : RoundTrip (leave-to-see inOrder positive) past-affirmative
  "John left in order to see Mary."
order-text = refl , refl

order-negative : RoundTrip (leave-to-see inOrder negative) past-affirmative
  "John left in order not to see Mary."
order-negative = refl , refl

order-first : RoundTrip (leave-to-see inOrder negative) (initial-purpose past-simple)
  "In order not to see Mary, John left."
order-first = refl , refl

so-as-negative : RoundTrip (leave-to-see soAs negative) past-affirmative
  "John left so as not to see Mary."
so-as-negative = refl , refl

so-as-first : RoundTrip (leave-to-see soAs positive) (initial-purpose past-simple)
  "So as to see Mary, John left."
so-as-first = refl , refl

purpose-passive : RoundTrip
  (john does purpose-vp (home-head comeHome) (extended-purpose soAs negative) simple-aspect (passive seeV))
  past-affirmative "John came home so as not to be seen."
purpose-passive = refl , refl

order-roles : ∀ ρ → meaning ρ (leave-to-see inOrder negative) ≡
  with-purpose (one leaveV johnE) (negated-event (two seeV johnE maryE))
order-roles ρ = refl

order-literal : ∀ ρ → Literal ρ (leave-to-see inOrder negative)
order-literal ρ = refl , (refl , refl)

purpose-variants : ∀ ρ x h q a v i →
  interpret ρ (x does purpose-vp h (extended-purpose inOrder q) a v) (initial-purpose i) ≡
  interpret ρ (x does purpose-vp h (extended-purpose soAs q) a v) (statement (clause i))
purpose-variants ρ x h positive a v i = refl
purpose-variants ρ x h negative a v i = refl

order-phone : Sentence
order-phone = mary does purpose-vp (phone-head (just john)) (extended-purpose inOrder positive)
  simple-aspect self-exam

order-phone-text : RoundTrip order-phone (initial-purpose past-simple)
  "In order to examine herself, Mary called John."
order-phone-text = refl , refl

order-phone-roles : ∀ ρ → meaning ρ order-phone ≡
  with-purpose (two phoneObjectV maryE johnE) (two examineV maryE maryE)
order-phone-roles ρ = refl

-- The other finite VP has its own subject, modal and polarity.
purpose-could : Polarity → Inflection
purpose-could p = infl past p (with-modal canM) simple-aspect

leave-so-mary-sees : Sentence
leave-so-mary-sees = linked john leave (subordinate soThatC) mary (purpose-could positive)
  (transitive seeV (pro heP))

so-that-final : RoundTrip leave-so-mary-sees (connect past-simple)
  "John left so that Mary could see him."
so-that-final = refl , refl

so-that-initial : RoundTrip leave-so-mary-sees (fronted past-simple)
  "So that Mary could see him, John left."
so-that-initial = refl , refl

so-that-roles : ∀ ρ → meaning ρ leave-so-mary-sees ≡
  connection (subordinate soThatC) (one leaveV johnE) (purpose-could positive) (two seeV maryE (ρ heP))
so-that-roles ρ = refl

order-that-first : RoundTrip
  (linked john leave (subordinate inOrderThatC) mary (purpose-could positive) sleep)
  (fronted past-simple) "In order that Mary could sleep, John left."
order-that-first = refl , refl

order-that-negative : RoundTrip
  (linked john leave (subordinate inOrderThatC) mary (purpose-could negative) (transitive seeV (pro heP)))
  (connect past-simple) "John left in order that Mary could not see him."
order-that-negative = refl , refl

odd-purpose : Sentence
odd-purpose = this-book does purpose-vp (sv-head departure) (extended-purpose inOrder negative)
  simple-aspect sleep

odd-purpose-text : RoundTrip odd-purpose past-affirmative "This book left in order not to sleep."
odd-purpose-text = refl , refl

odd-purpose-fails : ∀ ρ → Literal ρ odd-purpose → ⊥
odd-purpose-fails ρ (_ , ())

no-order-object-controller : known-rejection (parse "In order to examine himself, Mary called John.") ≡ true
no-order-object-controller = refl

no-order-extraction : known-rejection (parse "Who did John come in order to see?") ≡ true
no-order-extraction = refl

missing-order-to : parse "John left in order not see Mary." ≡ rejected
  (stopped ("John" ∷ "left" ∷ "in" ∷ "order" ∷ "not" ∷ []) ("see" ∷ "Mary" ∷ []) negative-to)
missing-order-to = refl

missing-that-subject : parse "John left so that could sleep." ≡ rejected
  (stopped ("John" ∷ "left" ∷ "so" ∷ "that" ∷ []) ("could" ∷ "sleep" ∷ []) finite-purpose-subject)
missing-that-subject = refl

-- Standalone imperatives. Silent you can have either number. The
-- punctuation and contracted spelling do not supply tense or mood.
leave-order : Polarity → Number → Sentence
leave-order q n = imperative (command plain-command q n leave)

order-leave : TwoReadings "Leave."
  (analysis (leave-order positive singular) (issue period))
  (analysis (leave-order positive plural) (issue period))
order-leave = refl , (refl , refl)

order-stay : TwoReadings "Don't leave."
  (written (leave-order negative singular) (issue period) (contract-not ascii ∷ []))
  (written (leave-order negative plural) (issue period) (contract-not ascii ∷ []))
order-stay = refl , (refl , refl)

order-stay-expanded : TwoReadings "Do not leave."
  (analysis (leave-order negative singular) (issue period))
  (analysis (leave-order negative plural) (issue period))
order-stay-expanded = refl , (refl , refl)

order-stay-content : ∀ ρ n mark →
  interpret ρ (leave-order negative n) (issue mark) ≡
  message (imperative-force plain-command) (negated-event (one leaveV (ρ (addressee n))))
order-stay-content ρ n mark = refl

order-copula : TwoReadings "Don't be late!"
  (written (imperative (command plain-command negative singular (copular lateA))) (issue bang)
    (contract-not ascii ∷ []))
  (written (imperative (command plain-command negative plural (copular lateA))) (issue bang)
    (contract-not ascii ∷ []))
order-copula = refl , (refl , refl)

order-one : RoundTrip (imperative (command plain-command positive singular self-exam))
  (issue period) "Examine yourself."
order-one = refl , refl

order-many : ShortPair (written (imperative (command please negative plural self-exam))
  (issue bang) (unchanged ∷ contract-not curly ∷ []))
  "Please don’t examine yourselves!" "Please do not examine yourselves!"
order-many = refl , (refl , (refl , refl))

order-many-content : ∀ ρ → interpret ρ (imperative (command please negative plural self-exam)) (issue bang) ≡
  message (imperative-force please) (negated-event (two examineV (ρ youPlP) (ρ youPlP)))
order-many-content ρ = refl

-- A negative command and a report of it agree on the prohibition.
-- The act of telling is outside the negation.
quoted-prohibition : Sentence
quoted-prohibition = direct-speech mary (report-tell john)
  (quote-directive (command plain-command negative singular leave) period) refl

quoted-prohibition-text : ShortPair (written quoted-prohibition (quote-form past straight-quotes)
  (unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ unchanged ∷ contract-not ascii ∷ []))
  "Mary told John, \"Don't leave.\"" "Mary told John, \"Do not leave.\""
quoted-prohibition-text = refl , (refl , (refl , refl))

quoted-prohibition-content : ∀ ρ → meaning ρ quoted-prohibition ≡
  quotation-of (report-tell john) maryE (just johnE) (directive plain-command)
    (negated-event (one leaveV johnE))
quoted-prohibition-content ρ = refl

quoted-prohibition-literal : ∀ ρ → Literal ρ quoted-prohibition
quoted-prohibition-literal ρ = refl , (refl , refl)

reported-prohibition : RoundTrip (mary does control-o-to tellV john lower-not leave)
  past-affirmative "Mary told John not to leave."
reported-prohibition = refl , refl

reported-prohibition-content : ∀ ρ → meaning ρ (mary does control-o-to tellV john lower-not leave) ≡
  oc tellV maryE johnE (negated-event (one leaveV johnE))
reported-prohibition-content ρ = refl

request-negative : RoundTrip (direct-speech mary (report-ask (just john))
  (quote-directive (command please negative singular leave) bang) refl)
  (quote-form past curly-quotes) "Mary asked John, “Please do not leave!”"
request-negative = refl , refl

reported-request-negative : RoundTrip (mary does control-o-to requestV john lower-not leave)
  past-affirmative "Mary asked John not to leave."
reported-request-negative = refl , refl

quoted-reflexive : RoundTrip (direct-speech mary (report-tell john)
  (quote-directive (command plain-command negative singular self-exam) period) refl)
  (quote-form past straight-quotes) "Mary told John, \"Do not examine yourself.\""
quoted-reflexive = refl , refl

quoted-plural : RoundTrip (direct-speech mary (report-tell (common thePluralD plain boyN))
  (quote-directive (command plain-command negative plural self-exam) period) refl)
  (quote-form past straight-quotes) "Mary told the boys, \"Do not examine yourselves.\""
quoted-plural = refl , refl

reported-reflexive : RoundTrip (mary does control-o-to tellV john lower-not self-exam)
  past-affirmative "Mary told John not to examine himself."
reported-reflexive = refl , refl

-- Negation leaves the lexical selection restrictions in place.
book-address : Context
book-address youSgP = bookE
book-address _ = personE

no-book-command : Literal book-address (imperative (command plain-command negative singular self-exam)) → ⊥
no-book-command (() , _)

order-negative-reflexive : RoundTrip (imperative (command plain-command negative singular self-exam))
  (issue period) "Do not examine yourself."
order-negative-reflexive = refl , refl

no-past-command : parse "Don't left." ≡ rejected
  (stopped ("Don't" ∷ []) ("left" ∷ []) imperative-base)
no-past-command = refl

no-command-gap : known-rejection (parse "Don't examine.") ≡ true
no-command-gap = refl

no-third-person-command : known-rejection (parse "Please examine himself.") ≡ true
no-third-person-command = refl

no-plural-command-to-john : known-rejection (parse "Mary told John, \"Don't examine yourselves.\"") ≡ true
no-plural-command-to-john = refl

-- Quantity questions. Countability determines both the marker and the
-- number of the head. Only a subject site controls finite agreement.
book-count water-amount : WhBody
book-count = wh-site (how-many plain bookN) mary-read
water-amount = wh-site (how-much plain waterN) (object-site direct mary (object-gap drinkV))

ask-book-count : RoundTrip (wh-query book-count) (ask past-simple) "How many books did Mary read?"
ask-book-count = refl , refl

ask-water-amount : RoundTrip (wh-query water-amount) (ask past-simple) "How much water did Mary drink?"
ask-water-amount = refl , refl

ask-count-present : RoundTrip (wh-query book-count) (ask present-simple) "How many books does Mary read?"
ask-count-present = refl , refl

know-book-count : RoundTrip (pro iP does wh-complement knowV past-simple book-count)
  present-affirmative "I know how many books Mary read."
know-book-count = refl , refl

know-water-amount : RoundTrip (pro iP does wh-complement knowV past-simple water-amount)
  present-affirmative "I know how much water Mary drank."
know-water-amount = refl , refl

quote-water-amount : RoundTrip (direct-speech john (report-ask nothing) (quote-query past-simple water-amount) refl)
  (quote-form past straight-quotes) "John asked, \"How much water did Mary drink?\""
quote-water-amount = refl , refl

many-subject much-subject : WhBody
many-subject = wh-site (how-many plain boyN) (subject-site self-exam)
much-subject = wh-site (how-much plain waterN) (subject-site (located hereAdv))

ask-many-subject : RoundTrip (wh-query many-subject) (ask present-simple) "How many boys examine themselves?"
ask-many-subject = refl , refl

ask-much-subject : RoundTrip (wh-query much-subject) (ask present-simple) "How much water is here?"
ask-much-subject = refl , refl

know-many-subject : RoundTrip (pro iP does wh-complement knowV present-simple many-subject)
  present-affirmative "I know how many boys examine themselves."
know-many-subject = refl , refl

know-much-subject : RoundTrip (pro iP does wh-complement knowV present-simple much-subject)
  present-affirmative "I know how much water is here."
know-much-subject = refl , refl

fronted-count : RoundTrip (wh-query (pp-site talkToV simple-path (how-many plain studentN) john))
  (ask past-simple) "To how many students did John talk?"
fronted-count = refl , refl

stranded-count : RoundTrip (wh-query (wh-site (how-many plain studentN) (object-site prep john (prep-gap talkToV))))
  (ask past-simple) "How many students did John talk to?"
stranded-count = refl , refl

old-book-count : Sentence
old-book-count = wh-query (wh-site (how-many (modified oldA) bookN) mary-read)

ask-old-book-count : RoundTrip old-book-count (ask (infl present positive no-modal perfect))
  "How many old books has Mary read?"
ask-old-book-count = refl , refl

count-content : ∀ ρ → meaning ρ old-book-count ≡
  quantity-inquiry bookN (nominal-restriction (property oldA bookE) (two readV maryE bookE))
count-content ρ = refl

amount-content : ∀ ρ → meaning ρ (wh-query water-amount) ≡ quantity-inquiry waterN (two drinkV maryE waterE)
amount-content ρ = refl

water-is-drinkable : ∀ ρ → Literal ρ (wh-query water-amount)
water-is-drinkable ρ = refl , refl

-- The same syntactic site also admits a poor literal theme.
drink-books : Sentence
drink-books = wh-query (wh-site (how-many plain bookN) (object-site direct mary (object-gap drinkV)))

odd-drink-count : RoundTrip drink-books (ask past-simple) "How many books did Mary drink?"
odd-drink-count = refl , refl

no-literal-drink-books : ∀ ρ → Literal ρ drink-books → ⊥
no-literal-drink-books ρ (_ , ())

drink-activity : RoundTrip (mary does unary drinkActivityV) past-affirmative "Mary drank."
drink-activity = refl , refl

no-count-singular : known-rejection (parse "How many book did Mary read?") ≡ true
no-count-singular = refl

no-count-water : known-rejection (parse "How many water did Mary drink?") ≡ true
no-count-water = refl

no-amount-books : known-rejection (parse "How much books did Mary read?") ≡ true
no-amount-books = refl

no-count-verb-mismatch : known-rejection (parse "How many boys examines themselves?") ≡ true
no-count-verb-mismatch = refl

no-count-reflexive-mismatch : known-rejection (parse "How many boys examine himself?") ≡ true
no-count-reflexive-mismatch = refl

no-mass-verb-mismatch : parse "How much water are here?" ≡ rejected
  (stopped ("How" ∷ "much" ∷ "water" ∷ []) ("are" ∷ "here" ∷ []) (finite-verb (agr third singular)))
no-mass-verb-mismatch = refl

no-count-aux-mismatch : parse "How many books do Mary read?" ≡ rejected
  (stopped ("How" ∷ "many" ∷ "books" ∷ "do" ∷ "Mary" ∷ []) ("read" ∷ []) (inverted-agreement (agr third singular)))
no-count-aux-mismatch = refl

no-count-uninverted : known-rejection (parse "How many books Mary read?") ≡ true
no-count-uninverted = refl

no-amount-inverted : known-rejection (parse "I know how much water did Mary drink.") ≡ true
no-amount-inverted = refl

no-amount-resumptive : known-rejection (parse "How much water did Mary drink it?") ≡ true
no-amount-resumptive = refl

-- Nominal coordination. The entire phrase occupies one argument site.
open import English.Morphology using (agreement)

john-and-mary john-and-tom john-and-i : NP referential
john-and-mary = and-np john mary
john-and-tom = and-np john tom
john-and-i = and-np john (pro iP)

joined-subject : RoundTrip (john-and-mary does located hereAdv)
  present-affirmative "John and Mary are here."
joined-subject = refl , refl

joined-object : RoundTrip (mary does transitive seeV john-and-tom)
  past-affirmative "Mary saw John and Tom."
joined-object = refl , refl

joined-object-roles : ∀ ρ → meaning ρ (mary does transitive seeV john-and-tom) ≡
  two seeV maryE (groupE johnE tomE)
joined-object-roles ρ = refl

joined-subject-case : RoundTrip (john-and-i does located hereAdv)
  present-affirmative "John and I are here."
joined-subject-case = refl , refl

joined-object-case : RoundTrip (mary does transitive seeV john-and-i)
  past-affirmative "Mary saw John and me."
joined-object-case = refl , refl

joined-prep-case : RoundTrip (mary does with-prep talkToV john-and-i)
  past-affirmative "Mary talked to John and me."
joined-prep-case = refl , refl

joined-pronouns : RoundTrip (and-np (pro heP) (pro sheP) does located hereAdv)
  present-affirmative "He and she are here."
joined-pronouns = refl , refl

joined-object-pronouns : RoundTrip (mary does transitive seeV (and-np (pro heP) (pro sheP)))
  past-affirmative "Mary saw him and her."
joined-object-pronouns = refl , refl

joined-pronoun-roles : ∀ ρ → meaning ρ (john-and-i does self-exam) ≡
  two examineV (groupE johnE (ρ iP)) (groupE johnE (ρ iP))
joined-pronoun-roles ρ = refl

joined-phrase : parse-np "the boy and his brother" ≡
  and-np (common theD plain boyN) (possessed heRef brotherN) ∷ []
joined-phrase = refl

joined-possession : ∀ ρ → meaning ρ (and-np john (possessed heRef brotherN) does sleep) ≡
  possession (ρ heP) brotherE (one sleepV (groupE johnE brotherE))
joined-possession ρ = refl

-- Resolve person before selecting the plural reflexive. The two
-- occurrences of you below differ in number but give the same group agreement.
joined-first : agreement (and-np (pro youSgP) (pro iP)) ≡ agr first plural
joined-first = refl

joined-second : agreement (and-np john (pro youPlP)) ≡ agr second plural
joined-second = refl

joined-third : agreement john-and-mary ≡ agr third plural
joined-third = refl

joined-ourselves : RoundTrip (john-and-i does self-exam)
  present-affirmative "John and I examine ourselves."
joined-ourselves = refl , refl

joined-yourselves : TwoReadings "You and John examine yourselves."
  (analysis (and-np (pro youSgP) john does self-exam) present-affirmative)
  (analysis (and-np (pro youPlP) john does self-exam) present-affirmative)
joined-yourselves = refl , (refl , refl)

joined-themselves : RoundTrip (john-and-mary does self-exam)
  present-affirmative "John and Mary examine themselves."
joined-themselves = refl , refl

joined-binding : ∀ ρ → scope ρ (john-and-mary does self-exam) present-affirmative ≡
  readings (tensed present (pred₂ examineV (constant (groupE johnE maryE)) (constant (groupE johnE maryE))) ∷ [])
joined-binding ρ = refl

joined-control : RoundTrip (mary persuades john-and-tom to self-exam)
  past-affirmative "Mary persuaded John and Tom to examine themselves."
joined-control = refl , refl

joined-question : RoundTrip (john-and-mary does sleep)
  (question (clause present-simple)) "Do John and Mary sleep?"
joined-question = refl , refl

-- After and, I can start a new clause even though it cannot be a
-- second accusative conjunct. A coordinated NP can also be shared.
independent-after-object : RoundTrip
  (linked mary (transitive seeV john) (coordinate andC) (pro iP) past-simple sleep)
  (connect past-simple) "Mary saw John and I slept."
independent-after-object = refl , refl

joined-shared-subject : RoundTrip
  (linked john-and-mary (read-book this-book) (coordinate andC) john-and-mary present-simple sleep)
  (share-subject present) "John and Mary read this book and sleep."
joined-shared-subject = refl , refl

joined-literal : ∀ ρ → Literal ρ (john-and-mary does sleep)
joined-literal ρ = refl

odd-joined-subject : Sentence
odd-joined-subject = and-np john this-book does sleep

odd-joined-text : RoundTrip odd-joined-subject present-affirmative "John and this book sleep."
odd-joined-text = refl , refl

no-literal-joined-book : ∀ ρ → Literal ρ odd-joined-subject → ⊥
no-literal-joined-book ρ ()

no-singular-joined : known-rejection (parse "John and Mary is here.") ≡ true
no-singular-joined = refl

no-singular-inversion : known-rejection (parse "Does John and Mary sleep?") ≡ true
no-singular-inversion = refl

no-singular-reflexive : known-rejection (parse "John and Mary examine himself.") ≡ true
no-singular-reflexive = refl

no-wrong-group-person : known-rejection (parse "John and I examine themselves.") ≡ true
no-wrong-group-person = refl

no-left-objective : known-rejection (parse "Me and John are here.") ≡ true
no-left-objective = refl

no-right-objective : parse "John and me are here." ≡ rejected
  (stopped ("John" ∷ "and" ∷ []) ("me" ∷ "are" ∷ "here" ∷ []) (conjunct-case nominative))
no-right-objective = refl

no-left-subjective : known-rejection (parse "Mary saw I and John.") ≡ true
no-left-subjective = refl

no-right-subjective : parse "Mary saw John and I." ≡ rejected
  (stopped ("Mary" ∷ "saw" ∷ "John" ∷ "and" ∷ []) ("I" ∷ []) (conjunct-case accusative))
no-right-subjective = refl
