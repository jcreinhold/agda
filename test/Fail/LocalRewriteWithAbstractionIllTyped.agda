{-# OPTIONS --local-rewriting #-}

-- `with` on an expression that occurs in a local rewrite rule, in a module
-- where a later parameter depends on the type of the rule's argument.
--
-- With-abstraction leaves the rule and the type of its argument alone, so
-- the type of q below becomes  P w p  with  p : f (g y) ≡ true,  which is
-- ill-typed.  We report that.  Before, the with-function got a rule with
-- the wrong de Bruijn indices, and only --double-check rejected it.
--
-- This bug has no issue number yet.  Rename the test once it has one.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite

module LocalRewriteWithAbstractionIllTyped where

module _ (f g : Bool → Bool) (y : Bool) (@rewrite p : f (g y) ≡ true)
         (P : (b : Bool) → f b ≡ true → Set) (q : P (g y) p) where

  test : Bool → Bool
  test z with g y
  ... | _ = z
