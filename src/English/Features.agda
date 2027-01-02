{-# OPTIONS --safe #-}
module English.Features where

open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public

-- A judgement about a use within this fragment.
data Usage : Set where
  permitted excluded undecided : Usage

data ⊥ : Set where

record ⊤ : Set where
  constructor tt

infixr 4 _×_
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

-- Subject requirements and residual complement valence are independent.
data SubjectKind : Set where
  referential weather existential eventive extraposed : SubjectKind

-- Retain the former index name for existing infinitive examples.
infinitival : SubjectKind
infinitival = eventive

data Gap : Set where
  closed direct-object prep-object : Gap

data NonSubject : Gap → Set where
  direct : NonSubject direct-object
  prep   : NonSubject prep-object

instance
  direct-instance : NonSubject direct-object
  direct-instance = direct

  prep-instance : NonSubject prep-object
  prep-instance = prep

-- Unit selection is independent of inflection. A quantity of money
-- cannot satisfy the same slot as a duration or a distance.
data Dimension : Set where
  temporal spatial monetary : Dimension

data MeasureUnit : Dimension → Set where
  hourU dayU yearU : MeasureUnit temporal
  mileU meterU : MeasureUnit spatial
  dollarU : MeasureUnit monetary

-- A tiny domain, not an exhaustive ontology. personE models the
-- generic human participant used in the examples.
data Entity : Set where
  groupE : Entity → Entity → Entity
  unitE : ∀ {d} → MeasureUnit d → Entity
  houseE roofE eventE : Entity
  friendE brotherE sisterE factE ideaE : Entity
  johnE maryE benE dentistE patE personE manE boyE studentE teacherE : Entity
  treeE penE goalE tomE officeE singerE streetE : Entity
  problemE bookE partyE computerE hospitalE chairE riverE redE appleE telescopeE thingE : Entity
  deerE throneE castleE waterE weatherE timeE newsE scientistE flowerE : Entity

data Person : Set where
  first second third : Person

data Number : Set where
  singular plural : Number

data Tense : Set where
  present past : Tense

data Polarity : Set where
  positive negative : Polarity

data Modal : Set where
  canM willM mayM mustM shallM shouldM oughtM needM dareM : Modal

-- A present slot here means unmarked morphology. For example, should
-- is invariant, and past obligation uses had to, not a past of must.
data HasForm : Tense → Modal → Set where
  unmarked : ∀ {m} → HasForm present m
  could : HasForm past canM
  would : HasForm past willM
  might : HasForm past mayM

instance
  current-form : ∀ {m} → HasForm present m
  current-form = unmarked
  could-form : HasForm past canM
  could-form = could
  would-form : HasForm past willM
  would-form = would
  might-form : HasForm past mayM
  might-form = might

data Modality (t : Tense) : Set where
  no-modal : Modality t
  with-modal : (m : Modal) → ⦃ HasForm t m ⦄ → Modality t

data Aspect : Set where
  simple-aspect progressive perfect perfect-progressive : Aspect

record Inflection : Set where
  constructor infl
  field
    tense : Tense
    polarity : Polarity
    modality : Modality tense
    aspect : Aspect

-- Gerunds and present participles share the -ing auxiliary chain.
data IngAspect : Set where
  simple-ing perfect-ing : IngAspect

ing-aspect : IngAspect → Aspect
ing-aspect simple-ing = simple-aspect
ing-aspect perfect-ing = perfect

-- Keep the gerund-specific names available to existing clients.
GerundAspect : Set
GerundAspect = IngAspect

gerund-aspect : GerundAspect → Aspect
gerund-aspect = ing-aspect

-- Each auxiliary selects the form of the next verb, even if it is another auxiliary.
data VerbForm : Set where
  finite bare ing participle : VerbForm

data Auxiliary : VerbForm → VerbForm → Set where
  support : Auxiliary finite bare
  modal : Modal → Auxiliary finite bare
  perfect-have : ∀ {f} → Auxiliary f participle
  progressive-be : ∀ {f} → Auxiliary f ing
  passive-be : ∀ {f} → Auxiliary f participle

data Countability : Set where
  count mass : Countability

record Agreement : Set where
  constructor agr
  field
    person : Person
    number : Number

data Case : Set where
  nominative accusative : Case

-- A pronoun lexeme has no case or fixed referent in the tree.
data Pronoun : Set where
  iP youSgP heP sheP itP weP youPlP theyP : Pronoun
  thisP thatP theseP thoseP : Pronoun

data Role : Set where
  agent patient theme experiencer stimulus recipient goal location content : Role
  tool possessor : Role

data Restriction : Set where
  any human animate inanimate sentient physical edible drinkable physical-or-information : Restriction

record Argument : Set where
  constructor arg
  field
    role : Role
    restriction : Restriction

-- These properties are independent dimensions (not a tree of disjoint types).
record Profile : Set where
  constructor profile
  field
    isHuman isAnimate isSentient isPhysical isEdible isInformation isDrinkable : Bool

human-profile : Profile
human-profile = profile true true true true false false false

object-profile : Profile
object-profile = profile false false false true false false false

abstract-profile : Profile
abstract-profile = profile false false false false false false false

information-profile : Profile
information-profile = profile false false false false false true false

private
  both : Bool → Bool → Bool
  both true y = y
  both false _ = false

  shared : Profile → Profile → Profile
  shared (profile h a s p e i d) (profile h′ a′ s′ p′ e′ i′ d′) =
    profile (both h h′) (both a a′) (both s s′) (both p p′) (both e e′) (both i i′) (both d d′)

properties : Entity → Profile
properties (groupE x y) = shared (properties x) (properties y)
properties (unitE _) = abstract-profile
properties johnE = human-profile
properties tomE = human-profile
properties singerE = human-profile
properties officeE = object-profile
properties streetE = object-profile
properties maryE = human-profile
properties benE = human-profile
properties dentistE = human-profile
properties patE = human-profile
properties personE = human-profile
properties manE = human-profile
properties boyE = human-profile
properties treeE = object-profile
properties flowerE = object-profile
properties studentE = human-profile
properties teacherE = human-profile
properties penE = object-profile
properties goalE = abstract-profile
properties thingE = object-profile
properties telescopeE = object-profile
properties deerE = profile false true true true false false false
properties appleE = profile false false false true true false false
properties partyE = object-profile
properties bookE = object-profile
properties computerE = object-profile
properties hospitalE = object-profile
properties chairE = object-profile
properties riverE = object-profile
properties throneE = object-profile
properties castleE = object-profile
properties waterE = record object-profile { isDrinkable = true }
properties weatherE = abstract-profile
properties timeE = abstract-profile
properties houseE = object-profile
properties roofE = object-profile
properties eventE = abstract-profile
properties friendE = human-profile
properties brotherE = human-profile
properties sisterE = human-profile
properties factE = information-profile
properties ideaE = information-profile
properties newsE = information-profile
properties scientistE = human-profile
properties problemE = abstract-profile
properties redE = abstract-profile

satisfies : Entity → Restriction → Bool
satisfies x any = true
-- Apply the whole restriction to each member. In particular a mixed
-- group need not be inanimate just because it is not wholly animate.
satisfies (groupE x y) r = both (satisfies x r) (satisfies y r)
satisfies x human = Profile.isHuman (properties x)
satisfies x animate = Profile.isAnimate (properties x)
satisfies x inanimate with Profile.isAnimate (properties x)
... | true = false
... | false = true
satisfies x sentient = Profile.isSentient (properties x)
satisfies x physical = Profile.isPhysical (properties x)
satisfies x edible = Profile.isEdible (properties x)
satisfies x drinkable = Profile.isDrinkable (properties x)
satisfies x physical-or-information with Profile.isInformation (properties x)
... | true = true
... | false = Profile.isPhysical (properties x)

Meets : Entity → Argument → Set
Meets x a = satisfies x (Argument.restriction a) ≡ true
