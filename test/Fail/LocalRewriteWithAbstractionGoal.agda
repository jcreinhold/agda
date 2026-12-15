{-# OPTIONS --local-rewriting #-}

-- `with` on an expression that occurs in a local rewrite rule and in the goal.
--
-- With-abstraction leaves the rule and the type of its argument alone, so
-- below the goal becomes  f x ≡ w  while p keeps the type  f x ≡ true.
-- Before, the type of p became  f x ≡ w  too, though its rule stayed
-- f x ↦ true,  and Agda accepted this module.
--
-- This bug has no issue number yet.  Rename the test once it has one.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

module LocalRewriteWithAbstractionGoal where

module _ (f : Bool → Bool) (x : Bool) (@rewrite p : f x ≡ true) where

  test : Bool → f x ≡ true
  test z with true
  ... | true  = p
  ... | false = p
