{-# OPTIONS --safe #-}
module English.Scope where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import English.Semantics
open import English.Clause
open import English.Modals
open import English.Parse using (Analysis; written)

-- The index counts available binders. A closed formula cannot refer
-- to a free variable. The innermost binder supplies "here".
data Index : Nat → Set where
  here : ∀ {n} → Index (suc n)
  up : ∀ {n} → Index n → Index (suc n)

data Term (n : Nat) : Set where
  constant : Entity → Term n
  bound : Index n → Term n

data Binder : Set where
  every some : Modifier → Noun count → Binder

data Formula (n : Nat) : Set where
  pred₁ : Unary → Term n → Formula n
  pred₂ : Binary → Term n → Term n → Formula n
  has-property : Adjective → Term n → Formula n
  has-noun : Modifier → Noun count → Term n → Formula n
  quantify : Binder → Formula (suc n) → Formula n
  neg : Formula n → Formula n
  tensed : Tense → Formula n → Formula n
  modalized : Modal → Formula n → Formula n
  aspectualized : Aspect → Formula n → Formula n

-- Scope coverage is independent of syntactic well-formedness and Literal.
data ScopeResult : Set where
  outside-fragment : ScopeResult
  readings : List (Formula zero) → ScopeResult

private
  data Operand : Set where
    known : Entity → Operand
    quantified : Binder → Operand
    unsupported : Operand

  operand : Context → NP referential → Operand
  operand ρ (and-np x y) with operand ρ x | operand ρ y
  ... | known a | known b = known (groupE a b)
  ... | _ | _ = unsupported
  operand ρ (common everyD m n) = quantified (every m n)
  operand ρ (common aD m n) = quantified (some m n)
  operand ρ x@(fixed _) = known (entity ρ x)
  operand ρ (pro p) = known (ρ p)
  operand ρ x@(common theD plain _) = known (entity ρ x)
  operand ρ x@(common thisD plain _) = known (entity ρ x)
  operand ρ x@(common thatD plain _) = known (entity ρ x)
  operand _ _ = unsupported

  -- Adjacent universals commute, as do adjacent existentials. If the
  -- operator separates them, keep both orders even for like binders.
  when-mixed : Binder → Binder → List (Formula zero) → List (Formula zero)
  when-mixed (every _ _) (every _ _) _ = []
  when-mixed (some _ _) (some _ _) _ = []
  when-mixed _ _ xs = xs

  -- Tense takes widest scope. Aspect stays next to the predicate.
  -- Each reading fixes the relative order of the modal and negation.
  record Operators : Set where
    constructor ops
    field
      tense : Tense
      polarity : ModalNegation
      modality : Maybe Modal
      aspect : Aspect

  module _ (o : Operators) where
    open Operators o

    inner : ∀ {n} → Formula n → Formula n
    inner p with aspect
    ... | simple-aspect = p
    ... | a = aspectualized a p

    block : ∀ {n} → Formula n → Formula n
    block p with polarity | modality
    ... | unnegated | nothing = p
    ... | _ | nothing = neg p
    ... | unnegated | just m = modalized m p
    ... | negates-modal | just m = neg (modalized m p)
    ... | negates-event | just m = modalized m (neg p)

    single : Operand → (∀ {n} → Term n → Formula n) → ScopeResult
    single unsupported _ = outside-fragment
    single (known x) f = readings (tensed tense (block (inner (f (constant x)))) ∷ [])
    single (quantified q) f with polarity | modality
    ... | unnegated | nothing = readings (tensed tense (quantify q (inner (f (bound here)))) ∷ [])
    ... | _ | _ = readings
      (tensed tense (quantify q (block (inner (f (bound here))))) ∷
       tensed tense (block (quantify q (inner (f (bound here))))) ∷ [])

    -- Exchange binder order and variable indices together. Predicate
    -- argument order stays fixed, including under passive-by.
    orders : Binder → Binder → Formula 2 → Formula 2 → ScopeResult
    orders x y p r with polarity | modality
    ... | unnegated | nothing = readings
      (tensed tense (quantify x (quantify y p)) ∷
       when-mixed x y (tensed tense (quantify y (quantify x r)) ∷ []))
    ... | _ | _ = readings
      (tensed tense (quantify x (quantify y (block p))) ∷
       tensed tense (quantify x (block (quantify y p))) ∷
       tensed tense (block (quantify x (quantify y p))) ∷
       tensed tense (quantify y (block (quantify x r))) ∷
       when-mixed x y (tensed tense (quantify y (quantify x (block r))) ∷
                       tensed tense (block (quantify y (quantify x r))) ∷ []))

    pair : Operand → Operand → (∀ {n} → Term n → Term n → Formula n) → ScopeResult
    pair unsupported _ _ = outside-fragment
    pair _ unsupported _ = outside-fragment
    pair (known x) y f = single y (λ b → f (constant x) b)
    pair x (known y) f = single x (λ a → f a (constant y))
    pair (quantified x) (quantified y) f = orders x y
      (inner (f (bound (up here)) (bound here)))
      (inner (f (bound here) (bound (up here))))

    clause-scope : Context → Operand → VP referential closed → ScopeResult
    clause-scope ρ x (unary v) = single x (pred₁ v)
    clause-scope ρ x (copular a) = single x (has-property a)
    -- Predicative "a" tests membership without binding a new individual.
    clause-scope ρ x (copular-np (common aD m n)) = single x (has-noun m n)
    clause-scope ρ x (reflexive v) = single x (λ a → pred₂ v a a)
    clause-scope ρ x (transitive v y) = pair x (operand ρ y) (pred₂ v)
    clause-scope ρ x (particle-first v y _) = pair x (operand ρ y) (pred₂ (phrasal v))
    clause-scope ρ x (passive-by v y) = pair x (operand ρ y) (λ a b → pred₂ v b a)
    clause-scope _ _ _ = outside-fragment

  plain-negation : Polarity → ModalNegation
  plain-negation positive = unnegated
  plain-negation negative = negates-event

  -- Different uses need not yield different scope formulas. Project
  -- each reading to time and order before enumerating binder positions.
  anchor : Inflection → ModalTime → Tense
  anchor (infl t _ no-modal _) _ = t
  anchor _ past-time = past
  anchor _ _ = present

  same-time : ModalTime → ModalTime → Bool
  same-time past-time past-time = true
  same-time past-time _ = false
  same-time _ past-time = false
  same-time _ _ = true

  occurs : ModalTime → ModalNegation → List ModalReading → Bool
  occurs _ _ [] = false
  occurs t n (modal-reading _ u m ∷ rs) with same-time t u | n | m
  ... | true | unnegated | unnegated = true
  ... | true | negates-event | negates-event = true
  ... | true | negates-modal | negates-modal = true
  ... | _ | _ | _ = occurs t n rs

  append : List (Formula zero) → List (Formula zero) → List (Formula zero)
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  -- Do not silently drop an unsupported predicate.
  combine : ScopeResult → ScopeResult → ScopeResult
  combine (readings xs) (readings ys) = readings (append xs ys)
  combine _ _ = outside-fragment

statement-scope : Context → NP referential → VP referential closed → Inflection → ScopeResult
statement-scope ρ x v i@(infl t p _ a) with modal-view i v
... | plain-vp = clause-scope (ops t (plain-negation p) nothing a) ρ (operand ρ x) v
... | operator m b w = alternatives (modal-readings declarative i v)
  where
  alternatives : List ModalReading → ScopeResult
  alternatives [] = readings []
  alternatives (modal-reading _ time n ∷ rs) with occurs time n rs
  ... | true = alternatives rs
  ... | false =
    combine (clause-scope (ops (anchor i time) n (just m) b) ρ (operand ρ x) w)
            (alternatives rs)

scope : Context → (s : Sentence) → ClauseForm s → ScopeResult
scope ρ (simple {referential} x v) (statement (clause i)) = statement-scope ρ x v i
scope ρ (simple {referential} x v) (emphatic t _) = statement-scope ρ x v (simple-positive t)
scope _ _ _ = outside-fragment

scope-of : Context → Analysis → ScopeResult
scope-of ρ (written s form _) = scope ρ s form

-- D contains individuals. W is an evaluation point (e.g. world and
-- time). The model supplies the interpretation of each verbal operator.
record Model (D W : Set) : Set where
  field
    domain : List D
    individual : Entity → D
    noun : Noun count → W → D → Bool
    adjective : Adjective → W → D → Bool
    intransitive : Unary → W → D → Bool
    relation : Binary → W → D → D → Bool
    time : Tense → (W → Bool) → W → Bool
    mode : Modal → (W → Bool) → W → Bool
    viewpoint : Aspect → (W → Bool) → W → Bool

private
  not : Bool → Bool
  not true = false
  not false = true

  exists-in : ∀ {D : Set} → (D → Bool) → List D → Bool
  exists-in f [] = false
  exists-in f (x ∷ xs) with f x
  ... | true = true
  ... | false = exists-in f xs

  extend : ∀ {n} {D : Set} → (Index n → D) → D → Index (suc n) → D
  extend env x here = x
  extend env x (up k) = env k

module _ {D W : Set} (model : Model D W) where
  open Model model
  private
    value : ∀ {n} → (Index n → D) → Term n → D
    value env (constant e) = individual e
    value env (bound k) = env k

    restrict : Modifier → Noun count → W → (D → Bool) → D → Bool
    restrict m c w f x with noun c w x
    ... | false = false
    ... | true with m
    ...   | plain = f x
    ...   | modified a with adjective a w x
    ...     | false = false
    ...     | true = f x

    evaluate : ∀ {n} → (Index n → D) → Formula n → W → Bool
    evaluate env (pred₁ v x) w = intransitive v w (value env x)
    evaluate env (pred₂ v x y) w = relation v w (value env x) (value env y)
    evaluate env (has-property a x) w = adjective a w (value env x)
    evaluate env (has-noun m c x) w = restrict m c w (λ _ → true) (value env x)
    evaluate env (quantify (some m c) p) w =
      exists-in (restrict m c w (λ x → evaluate (extend env x) p w)) domain
    evaluate env (quantify (every m c) p) w =
      not (exists-in (restrict m c w (λ x → not (evaluate (extend env x) p w))) domain)
    evaluate env (neg p) w = not (evaluate env p w)
    evaluate env (tensed t p) w = time t (evaluate env p) w
    evaluate env (modalized m p) w = mode m (evaluate env p) w
    evaluate env (aspectualized a p) w = viewpoint a (evaluate env p) w

  true-in : Formula zero → W → Bool
  true-in = evaluate (λ ())
