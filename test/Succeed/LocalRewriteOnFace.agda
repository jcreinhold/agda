{-# OPTIONS --cubical --local-rewriting #-}

-- A face that fixes an interval variable of a local rewrite rule gave an
-- internal error.  The face map sends the variable to i0 or i1, so it does
-- not rename the variables of the rule.  On the face, Agda now checks the
-- rule again from its equation.
--
-- This bug has no issue number yet.  Rename this test, and
-- test/Fail/LocalRewriteOnFace*, once it has one.

module LocalRewriteOnFace where

open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

{-# BUILTIN REWRITE _≡_ #-}

postulate
  B   : Set
  G   : I → B
  F   : I → B → B
  not : Bool → Bool

------------------------------------------------------------------------
-- Faces of terms

module Hcomp (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  test : A
  test = primHComp {φ = i} (λ _ _ → g i) a

  -- No term here matches the rule.
  test₁ : A
  test₁ = primHComp {φ = i} (λ _ _ → g i0) (g (primINeg i1))

  -- On the face i = i0 the rule is g i0 ↦ a.
  test₂ : A
  test₂ = primHComp {φ = primINeg i} (λ _ _ → g i) a

  test₃ : A
  test₃ = primHComp {φ = primINeg i} (λ _ _ → g i0) a

module PartialElements
         (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a)
         (P : Partial i A → Set) where

  test : P (λ _ → g i) → P (λ _ → a)
  test q = q

-- The variable is on the right-hand side of the rule.
module RuleRightSide
         (A : Set) (g : A → A) (h : I → A) (a : A) (i : I)
         (@rewrite p : g a ≡ h i)
         (P : Partial i A → Set) where

  test : P (λ _ → g a) → P (λ _ → h i)
  test q = q

-- The head of the rule is a postulate.
module PostulateHead
         (b : B) (i : I) (@rewrite p : G i ≡ b)
         (P : Partial i B → Set) where

  test : P (λ _ → G i) → P (λ _ → b)
  test q = q

module JoinFace
         (A : Set) (g : I → A) (a : A) (i j : I) (@rewrite p : g i ≡ a)
         (P : Partial (primIMax i j) A → Set) where

  test : P (λ _ → g i) → P (λ _ → a)
  test q = q

-- On the face i = i1, the argument primIMin i j reduces to j.
module MinArg
         (A : Set) (g : I → A) (a : A) (i j : I)
         (@rewrite p : g (primIMin i j) ≡ a) where

  test : A
  test = primHComp {φ = i} (λ _ _ → g j) a

-- On the face i = i1, the equation g i ≡ g i1 holds, so it is not a rule.
module EquationHolds
         (A : Set) (g : I → A) (i : I) (@rewrite p : g i ≡ g i1) where

  test : A
  test = primHComp {φ = i} (λ _ _ → g i) (g i1)

  h : Partial i (g i ≡ g i1)
  h (i = i1) = λ _ → g i

-- The first rule on a face can reduce the left-hand side of the second.
module TwoRules
         (A : Set) (g : I → I → A) (f : A → A) (a : A) (i j : I)
         (@rewrite p : g i j ≡ a) (@rewrite q : f (g i i1) ≡ a) where

  test₁ : A
  test₁ = primHComp {φ = primIMin i j} (λ _ _ → g i j) a

  test₂ : A
  test₂ = primHComp {φ = j} (λ _ _ → f a) a

  test₃ : A
  test₃ = primHComp {φ = primIMax i j} (λ _ _ → g i j) a

  h : Partial (primIMin i (primINeg j)) (g i1 i0 ≡ a)
  h (i = i1) (j = i0) = λ _ → a

-- A rule that binds a variable.
module BoundVar
         (b : B) (i : I)
         (@rewrite p : ∀ x → F i (F i x) ≡ F i x) (@rewrite q : F i0 b ≡ b)
         where

  test₁ : B
  test₁ = primHComp {φ = i} (λ _ _ → F i1 (F i1 b)) (F i1 b)

  test₂ : B
  test₂ = primHComp {φ = primINeg i} (λ _ _ → F i0 (F i0 b)) b

  h : Partial i (F i1 (F i1 b) ≡ F i1 b)
  h (i = i1) = λ _ → F i b

------------------------------------------------------------------------
-- Face patterns

module Clause (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  h : Partial i A
  h (i = i1) = a

  -- The clauses use the rule g i1 ↦ a, or g i0 ↦ a.
  h₁ : Partial i (g i1 ≡ a)
  h₁ (i = i1) = λ _ → a

  h₂ : Partial i (g i ≡ a)
  h₂ (i = i1) = λ _ → g i

  h₃ : Partial (primINeg i) (g i0 ≡ a)
  h₃ (i = i0) = λ _ → a

module PatternLambda
         (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  h : Partial i A
  h = λ { (i = i1) → a }

  h₁ : Partial i (g i1 ≡ a)
  h₁ = λ { (i = i1) → λ _ → a }

  sys : (j : I) → Partial (primIMax i j) A
  sys j = λ { (i = i1) → g i1 ; (j = i1) → a }

-- Metas solved on a face.
module Metas (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  id : (C : Set) → C → C
  id C x = x

  h : Partial i (g i1 ≡ a)
  h (i = i1) = id _ (λ _ → a)

  test : A
  test = primHComp {φ = i} (λ _ _ → id _ (g i)) (id _ a)

------------------------------------------------------------------------
-- Where blocks and with-abstractions under a face pattern

module Where (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  h : Partial i A
  h (i = i1) = aux
    where
    aux : A
    aux = primHComp {φ = i1} (λ _ _ → g i1) a

  -- The boundary of aux needs the rule g i1 ↦ a.
  h₁ : Partial i (g i1 ≡ a)
  h₁ (i = i1) = aux
    where
    aux : g i1 ≡ a
    aux _ = a

module WhereTwoVariables
         (A : Set) (g : I → I → A) (a : A) (i j : I)
         (@rewrite p : g i j ≡ a) where

  h : Partial (primIMin i j) (g i0 i0 ≡ g i0 i0)
  h (i = i1) (j = i1) = aux true
    where
    aux : Bool → g i0 i0 ≡ g i0 i0
    aux true  _ = g i0 i0
    aux false _ = g i0 i0

module With (A : Set) (g : I → A) (a : A) (i : I) (@rewrite p : g i ≡ a) where

  h : Partial i (g i1 ≡ a)
  h (i = i1) with not true
  ... | true  = λ _ → g i
  ... | false = λ _ → a
