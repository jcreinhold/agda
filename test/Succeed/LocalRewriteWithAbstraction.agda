{-# OPTIONS --local-rewriting #-}

-- `with` in a module that has a local rewrite rule.
--
-- With-abstraction used to shift the type of the rule's argument but not the
-- rule, so the rule kept its old de Bruijn indices.  That gave an internal
-- error, or a with-function with the wrong rule, which --double-check rejects.
--
-- This bug has no issue number yet.  Rename the test once it has one.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

module LocalRewriteWithAbstraction where

postulate
  not : Bool → Bool

-- The new variable lands before x.
-- The old rule then named the new variable: an internal error.

module Before (f : Bool → Bool) (x : Bool) (@rewrite p : f x ≡ true) where

  test : Bool → Bool
  test z with f false
  ... | _ = f x

  -- The right-hand sides need the rule.

  test₂ : Bool → f x ≡ true
  test₂ z with f false
  ... | true  = refl
  ... | false = refl

-- The new variable lands between b and x.
-- The old rule was then  b x ↦ true,  which --double-check rejected.

module Between (f : Bool → Bool) (x b : Bool) (@rewrite p : f x ≡ true) where

  test : Bool → Bool
  test z with not b
  ... | _ = f x

  test₂ : Bool → f x ≡ true
  test₂ z with not b
  ... | _ = refl

  -- A with under a with, and two with-expressions at once.

  nested : Bool → f x ≡ true
  nested z with not b
  ... | true = refl
  ... | false with f false
  ...   | true  = refl
  ...   | false = refl

  two : Bool → f x ≡ true
  two z with not b | f false
  ... | true  | _     = refl
  ... | false | true  = refl
  ... | false | false = refl

  -- With an equation.

  inspect : Bool → f x ≡ true
  inspect z with f false in eq
  ... | true  = refl
  ... | false = refl

  -- The with-expression is an argument of the function, or mentions one.

  arg : Bool → f x ≡ true
  arg z with not z
  ... | true  = refl
  ... | false = refl

  arg₂ : (y : Bool) → f y ≡ false → f x ≡ true
  arg₂ y q with f y
  ... | true  = refl
  ... | false = refl

  -- A with in a where block, and a where block under a with.

  inWhere : Bool → f x ≡ true
  inWhere z = aux
    where
    aux : f x ≡ true
    aux with not b
    ... | _ = refl

  underWith : Bool → f x ≡ true
  underWith z with not b
  ... | _ = aux
    where
    aux : f x ≡ true
    aux = refl

  -- Copatterns.

  record R : Set where
    field
      fst : f x ≡ true
      snd : Bool
  open R

  r : Bool → R
  fst (r z) with not b
  ... | true  = refl
  ... | false = refl
  snd (r z) with f false
  ... | _ = f x

-- The rule has a pattern variable.

module PatVar (h : Bool → Bool → Bool) (b : Bool)
              (@rewrite p : ∀ {y} → h b y ≡ y) where

  test : (z : Bool) → h b z ≡ z
  test z with not b
  ... | _ = refl

  test₂ : (z : Bool) → h b z ≡ z
  test₂ z with h true false
  ... | true  = refl
  ... | false = refl

-- The with-expression mentions the argument of the rule.

module UsesArg (f : Bool → Bool) (x : Bool) (@rewrite p : f x ≡ true)
               (k : f x ≡ true → Bool) where

  test : Bool → f x ≡ true
  test z with k p
  ... | true  = refl
  ... | false = p

-- The type of the with-expression mentions variables of the rule.

module InType (T : Bool → Set) (f : Bool → Bool) (x : Bool)
              (@rewrite p : f x ≡ true)
              (t : T (f false)) (k : T (f false) → Bool) where

  test : Bool → f x ≡ true
  test z with k t
  ... | true  = refl
  ... | false = refl

-- The rule belongs to an outer module.

module Outer (f : Bool → Bool) (x : Bool) (@rewrite p : f x ≡ true) where
  module Inner (b : Bool) where

    test : Bool → f x ≡ true
    test z with not b
    ... | true  = refl
    ... | false = refl

-- Two rules.

module Two (f : Bool → Bool) (x : Bool) (@rewrite p : f x ≡ true)
           (g : Bool → Bool) (y : Bool) (@rewrite q : g y ≡ false) where

  both : f x ≡ true → g y ≡ false → Bool
  both _ _ = true

  test : Bool → Bool
  test z with g x
  ... | true  = both refl refl
  ... | false = both refl refl

  test₂ : Bool → Bool
  test₂ z with g x | f y
  ... | _ | _ = both refl refl

-- The rewrite keyword.

module Rewrite (f : Bool → Bool) (x b : Bool) (@rewrite p : f x ≡ true)
               (q : not b ≡ f x) where

  test : Bool → not b ≡ true
  test z rewrite q = refl
