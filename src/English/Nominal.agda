{-# OPTIONS --safe #-}
module English.Nominal where

open import English.Features public
open import English.Adjectives public

data Fixed : Set where
  johnName maryName benName patName tomName colorRed : Fixed

data Noun : Countability → Set where
  unitN : ∀ {d} → MeasureUnit d → Noun count
  bookN partyN problemN appleN computerN chairN hospitalN dentistN personN : Noun count
  riverN deerN throneN castleN manN telescopeN studentN thingN : Noun count
  boyN treeN teacherN penN goalN officeN singerN streetN scientistN flowerN : Noun count
  houseN roofN eventN : Noun count
  friendN brotherN sisterN factN ideaN : Noun count
  waterN weatherN timeN newsN : Noun mass

-- A determiner that accepts any ordinary noun still excludes mass plurals.
data NounNumber : Countability → Number → Set where
  oneCount : NounNumber count singular
  manyCount : NounNumber count plural
  uncounted : NounNumber mass singular

data Determiner : Countability → Number → Set where
  thisD thatD theD : ∀ {c} → Determiner c singular
  aD everyD : Determiner count singular
  theseD thoseD thePluralD barePlural : Determiner count plural
  bareMass : Determiner mass singular
  enoughPlural bothThe : Determiner count plural
  enoughMass : Determiner mass singular
  suchD noD noSuchD allThe halfThe : ∀ {c n} → NounNumber c n → Determiner c n

-- Number on the unit is determined by the numeral. Keep this small
-- nominal fragment separate from unconstrained referential objects.
data Numeral : Set where
  oneNum twoNum threeNum fourNum fiveNum sixNum sevenNum eightNum nineNum tenNum : Numeral

numeral-number : Numeral → Number
numeral-number oneNum = singular
numeral-number _ = plural

data Measure (d : Dimension) : Set where
  measure : Numeral → MeasureUnit d → Measure d

-- The number of the ranked set and the number of the whole NP
-- can differ: "one of the oldest books" takes singular agreement.
data Rank : Number → Number → Set where
  top : ∀ {n} → Rank n n
  one-of : Rank plural singular

data Domain : Set where
  contextual class-set of-three : Domain

data Quantity : Countability → Set where
  moreQ : ∀ {c} → Quantity c
  fewerQ : Quantity count
  lessQ : Quantity mass
  asManyQ : Quantity count
  asMuchQ : Quantity mass

quantity-number : Countability → Number
quantity-number count = plural
quantity-number mass = singular

data Modifier : Set where
  plain : Modifier
  modified : Adjective → Modifier

-- In these phrases the degree expression precedes the indefinite
-- article. The second as / than is paired with its own standard.
data ArticleDegree (A : Set) : Set where
  soArt tooArt : Adjective → ArticleDegree A
  asArt : Adjective → A → ArticleDegree A
  noLessArt : A → ArticleDegree A

data Adverb : Set where
  carefullyAdv quicklyAdv slowlyAdv fastAdv wellAdv : Adverb

-- Fronted phrases used in exclamatives and concessives have a
-- separate distribution. They cannot become ordinary object NPs.
data FrontDegree : Set where
  whatArt : ∀ {c n} → NounNumber c n → Modifier → Noun c → FrontDegree
  howArt howeverArt : Adjective → Noun count → FrontDegree
  howAdj : Adjective → FrontDegree
  howAdv : Adverb → FrontDegree

nominal-front how-front exclamatory-front : FrontDegree → Bool
nominal-front (whatArt _ _ _) = true
nominal-front (howArt _ _) = true
nominal-front _ = false

how-front (howArt _ _) = true
how-front (howAdj _) = true
how-front (howAdv _) = true
how-front _ = false

exclamatory-front (whatArt _ _ _) = true
exclamatory-front d = how-front d

-- Lexical antecedent classes for relatives. This choice
-- depends on the head noun, independently of a context's referents.
data HeadClass : Set where
  personal nonpersonal : HeadClass

head-class : ∀ {c} → Noun c → HeadClass
head-class friendN = personal
head-class brotherN = personal
head-class sisterN = personal
head-class personN = personal
head-class boyN = personal
head-class manN = personal
head-class dentistN = personal
head-class studentN = personal
head-class teacherN = personal
head-class singerN = personal
head-class scientistN = personal
head-class _ = nonpersonal

data Relativizer : HeadClass → Set where
  thatR : ∀ {h} → Relativizer h
  whoR : Relativizer personal
  whichR : Relativizer nonpersonal

-- Only lexically licensed single participles occur before the noun.
-- Clauses after the noun are supplied by Syntax, like relatives.
data PreParticiple : Set where
  sleepingP runningP brokenP writtenP fallenP : PreParticiple

-- The same personal pronouns and names have possessive and object
-- forms. Demonstratives do not belong to this inventory.
data PersonalRef : Set where
  iRef youSgRef youPlRef heRef sheRef itRef weRef theyRef : PersonalRef
  name-ref : Fixed → PersonalRef

resolve-personal : ∀ {A : Set} → (Pronoun → A) → (Fixed → A) → PersonalRef → A
resolve-personal p _ iRef = p iP
resolve-personal p _ youSgRef = p youSgP
resolve-personal p _ youPlRef = p youPlP
resolve-personal p _ heRef = p heP
resolve-personal p _ sheRef = p sheP
resolve-personal p _ itRef = p itP
resolve-personal p _ weRef = p weP
resolve-personal p _ theyRef = p theyP
resolve-personal _ f (name-ref n) = f n

fixed-class : Fixed → HeadClass
fixed-class colorRed = nonpersonal
fixed-class _ = personal

-- In all three orders the description and the name share a referent.
-- The second member can identify it or supply a separate comment.
data Naming : Set where
  identifying added-name added-description : Naming

data Apposition : Set where
  by-relation : Naming → PersonalRef → Noun count → Apposition
  by-class : Modifier → Noun count → Apposition

apposition-order : Apposition → Naming
apposition-order (by-relation a _ _) = a
apposition-order (by-class _ _) = added-description

-- These nouns can name an activity expressed by a predicative gerund.
data ActivityNoun : Set where
  hobbyN jobN : ActivityNoun

data WhPhrase : Set where
  who what : WhPhrase
  which : Number → Modifier → Noun count → WhPhrase

data RelativeUse : Set where
  restrictive supplementary : RelativeUse

-- The head determines agreement and the relative marker. The object of
-- of can carry a relative of its own, with different agreement.
data Antecedent (A : Set) : RelativeUse → HeadClass → Set where
  common-head : ∀ {u c n} → Determiner c n → Modifier → (x : Noun c) → Antecedent A u (head-class x)
  of-head : ∀ {u c n} → Determiner c n → Modifier → (x : Noun c) → A → Antecedent A u (head-class x)
  name-head : (f : Fixed) → Antecedent A supplementary (fixed-class f)

data NounPhrase (R : RelativeUse → HeadClass → Set) (I M P G D : Set)
                (C : ∀ {c} → Noun c → Set) : SubjectKind → Set where
  and-np : NounPhrase R I M P G D C referential → NounPhrase R I M P G D C referential →
           NounPhrase R I M P G D C referential
  free-relative : WhPhrase → Inflection → D → NounPhrase R I M P G D C referential
  apposed : (f : Fixed) → fixed-class f ≡ personal → Apposition → NounPhrase R I M P G D C referential
  with-content : ∀ {c n} → Determiner c n → Modifier → (x : Noun c) → C x → NounPhrase R I M P G D C referential
  fixed : Fixed → NounPhrase R I M P G D C referential
  possessed : PersonalRef → Noun count → NounPhrase R I M P G D C referential
  common : ∀ {c n} → Determiner c n → Modifier → Noun c → NounPhrase R I M P G D C referential
  ranked : ∀ {n k} → Rank n k → Adjective → Noun count → Domain → NounPhrase R I M P G D C referential
  amount-noun : ∀ {c} → Quantity c → Modifier → Noun c → NounPhrase R I M P G D C referential
  article-noun : ArticleDegree (NounPhrase R I M P G D C referential) → Noun count → NounPhrase R I M P G D C referential
  this-one that-one : NounPhrase R I M P G D C referential
  pre-modified : ∀ {c n} → Determiner c n → PreParticiple → Noun c → NounPhrase R I M P G D C referential
  post-modified : ∀ {c n} → Determiner c n → Modifier → Noun c → P → NounPhrase R I M P G D C referential
  with-noun : ∀ {c n} → Determiner c n → Modifier → Noun c →
              NounPhrase R I M P G D C referential → NounPhrase R I M P G D C referential
  of-noun : ∀ {c n} → Determiner c n → Modifier → Noun c →
            NounPhrase R I M P G D C referential → NounPhrase R I M P G D C referential
  relative-np : ∀ {h} → (u : RelativeUse) → Antecedent (NounPhrase R I M P G D C referential) u h →
                Inflection → R u h → NounPhrase R I M P G D C referential
  to-modified : ∀ {c n} → Determiner c n → Modifier → Noun c → M → NounPhrase R I M P G D C referential
  to-subject : I → NounPhrase R I M P G D C eventive
  ing-subject : G → NounPhrase R I M P G D C eventive
  activity-name : PersonalRef → ActivityNoun → NounPhrase R I M P G D C eventive
  pro : Pronoun → NounPhrase R I M P G D C referential
  it : NounPhrase R I M P G D C weather
  anticipatory-it : NounPhrase R I M P G D C extraposed
  there : NounPhrase R I M P G D C existential

pattern relativized d m x i r = relative-np restrictive (common-head d m x) i r

-- Canonical mentions used by the original examples.
ref : ∀ {R I M P G D} {C : ∀ {c} → Noun c → Set} → Entity → NounPhrase R I M P G D C referential
ref (groupE x y) = and-np (ref x) (ref y)
ref (unitE u) = common theD plain (unitN u)
ref johnE = fixed johnName
ref tomE = fixed tomName
ref officeE = common theD plain officeN
ref streetE = common theD plain streetN
ref singerE = common aD plain singerN
ref maryE = fixed maryName
ref benE = fixed benName
ref patE = fixed patName
ref redE = fixed colorRed
ref partyE = common thisD plain partyN
ref bookE = common thisD plain bookN
ref problemE = common thisD plain problemN
ref personE = common aD plain personN
ref thingE = common aD plain thingN
ref manE = common aD plain manN
ref telescopeE = common aD plain telescopeN
ref boyE = common aD plain boyN
ref treeE = common aD plain treeN
ref flowerE = common aD plain flowerN
ref studentE = common aD plain studentN
ref teacherE = common aD plain teacherN
ref penE = common aD plain penN
ref goalE = common theD plain goalN
ref appleE = common theD plain appleN
ref computerE = common theD plain computerN
ref chairE = common theD plain chairN
ref hospitalE = common theD plain hospitalN
ref dentistE = common theD plain dentistN
ref riverE = common theD plain riverN
ref deerE = common theD plain deerN
ref throneE = common theD plain throneN
ref castleE = common theD plain castleN
ref waterE = common bareMass plain waterN
ref weatherE = common bareMass plain weatherN
ref timeE = common bareMass plain timeN
ref houseE = common theD plain houseN
ref roofE = common theD plain roofN
ref eventE = common theD plain eventN
ref friendE = common theD plain friendN
ref brotherE = common theD plain brotherN
ref sisterE = common theD plain sisterN
ref factE = common theD plain factN
ref ideaE = common theD plain ideaN
ref newsE = common bareMass plain newsN
ref scientistE = common aD plain scientistN
