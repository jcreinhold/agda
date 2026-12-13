{-# OPTIONS --cubical --local-rewriting #-}

-- In a clause for the face i = i1, the rule g i ↦ a is g i1 ↦ a.
-- It must not rewrite g i0.
--
-- This bug has no issue number yet.  Rename this test, with
-- test/Succeed/LocalRewriteOnFace, once it has one.

module LocalRewriteOnFaceClause where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

{-# BUILTIN REWRITE _≡_ #-}

module _ (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  h : Partial i (g i0 ≡ a)
  h (i = i1) = λ _ → a
