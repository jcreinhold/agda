{-# OPTIONS --local-rewriting #-}

-- `with` on an expression that occurs in a local rewrite rule.
--
-- With-abstraction leaves the rule and the type of its argument alone:
-- the with-function keeps the rule of its parent.  This used to be an
-- internal error, or a with-function that --double-check rejects.
--
-- This bug has no issue number yet.  Rename the test once it has one.

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

module LocalRewriteWithAbstractionOverlap where

postulate
  g₀ : Bool → Bool
  c  : Bool

-- The with-expression has free variables.

module Open (f g : Bool → Bool) (y : Bool) (@rewrite p : f (g y) ≡ true) where

  holds : f (g y) ≡ true → Bool
  holds _ = true

  test : Bool → Bool
  test z with g y
  ... | true  = holds refl
  ... | false = holds p

  -- With an equation.

  inspect : Bool → Bool
  inspect z with g y in eq
  ... | true  = holds refl
  ... | false = holds p

  -- The rewrite keyword.

  rew : g y ≡ y → (P : Bool → Set) → (Bool → P y) → P (g y)
  rew e P k rewrite e = k (holds refl)

-- A second with needs p.  The type of p still mentions g and y, as its rule
-- does, so the second with-function takes p after them.

module Second (f g : Bool → Bool) (y : Bool) (@rewrite p : f (g y) ≡ true)
              (k : true ≡ true → Bool) where

  test : Bool → Bool
  test z with g y
  ... | true  = z
  ... | false with k p
  ...   | true  = z
  ...   | false = k refl

-- The with-expression is closed.

module Closed (f : Bool → Bool) (@rewrite p : f (g₀ c) ≡ true) where

  holds : f (g₀ c) ≡ true → Bool
  holds _ = true

  test : Bool → Bool
  test z with g₀ c
  ... | true  = holds refl
  ... | false = holds p

-- The with-expression is the left-hand side of the rule, so we abstract
-- the right-hand side.

module Lhs (f : Bool → Bool) (x : Bool) (@rewrite p : f x ≡ true) where

  holds : f x ≡ true → Bool
  holds _ = true

  test : Bool → Bool
  test z with f x
  ... | true  = holds refl
  ... | false = holds p

-- The with-expression is a constructor form.

module Con (f : Nat → Nat) (n : Nat) (@rewrite p : f (suc n) ≡ 0) where

  holds : f (suc n) ≡ 0 → Bool
  holds _ = true

  test : Bool → Bool
  test z with suc n
  ... | zero  = holds refl
  ... | suc _ = holds p

  test₂ : Bool → Bool
  test₂ z with 0
  ... | zero  = holds refl
  ... | suc _ = holds p

  test₃ : Bool → Bool
  test₃ z with suc n | 0
  ... | _ | zero  = holds refl
  ... | _ | suc _ = holds p
