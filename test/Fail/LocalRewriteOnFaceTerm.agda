{-# OPTIONS --cubical --local-rewriting #-}

-- On the face i = i0, the rule g i ↦ a is g i0 ↦ a.
-- It must not rewrite g i1.
--
-- This bug has no issue number yet.  Rename this test, with
-- test/Succeed/LocalRewriteOnFace, once it has one.

module LocalRewriteOnFaceTerm where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

{-# BUILTIN REWRITE _≡_ #-}

module _ (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  test : A
  test = primHComp {φ = primINeg i} (λ _ _ → g i1) a
