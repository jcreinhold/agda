{-# OPTIONS --cubical --local-rewriting #-}

-- On the face i = i0, the equation q i ≡ f is (λ x → x) ≡ f, which is not
-- a legal rewrite rule.  Agda warns, and has no rule on that face.
-- On the face i = i1 the equation is f ≡ f, which holds.
--
-- This bug has no issue number yet.  Rename this test, with
-- test/Succeed/LocalRewriteOnFace, once it has one.

module LocalRewriteOnFaceIllegal where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path

{-# BUILTIN REWRITE _≡_ #-}

module _ (A : Set) (f : A → A) (q : (λ (x : A) → x) ≡ f) (i : I)
         (@rewrite p : q i ≡ f) where

  h : (x : A) → Partial (primINeg i) A
  h x (i = i0) = x

  k : (x : A) → Partial i (q i x ≡ f x)
  k x (i = i1) = λ _ → f x
