{-# OPTIONS --cubical --local-rewriting #-}

-- In a where block of a clause for the face i = i1, the rule g i ↦ a is
-- g i1 ↦ a.  It must not give the path aux the boundary g i0.
--
-- This bug has no issue number yet.  Rename this test, with
-- test/Succeed/LocalRewriteOnFace, once it has one.

module LocalRewriteOnFaceWhere where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

{-# BUILTIN REWRITE _≡_ #-}

module _ (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  h : Partial i A
  h (i = i1) = a
    where
    aux : g i0 ≡ a
    aux _ = a
