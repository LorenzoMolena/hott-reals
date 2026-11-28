module HoTTReals.Algebra.OrderedCommRing.PropertiesWithInt where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Algebra.CommRing
open import Cubical.Algebra.OrderedCommRing
open import Cubical.Algebra.OrderedCommRing.Morphisms
open import Cubical.Algebra.OrderedCommRing.Instances.Fast.Int
open import Cubical.Algebra.Ring

open import Cubical.Data.Fast.Int.Base  as ℤ hiding (_+_ ; -_ ; _-_ ; _·_)
import Cubical.Data.Fast.Int.Properties as ℤ
open import Cubical.Data.Fast.Int.Order as ℤ renaming (_<_ to _<ℤ_ ; _≤_ to _≤ℤ_)
open import Cubical.Data.Nat.Base as ℕ hiding (_+_ ; _·_ ; _^_)
open import Cubical.Data.NatPlusOne.Base
open import Cubical.Data.Sigma

open import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Tactics.CommRingSolver

private
  variable
    ℓ ℓ' : Level

module ℤ↪Theory
  (R : OrderedCommRing ℓ ℓ') ((ι , ιOCRMono) : OrderedCommRingMono ℤOrderedCommRing R)
  where

  open OrderedCommRingStr (snd R)
  open OrderedCommRingReasoning R
  open OrderedCommRingTheory R
  open RingTheory (OrderedCommRing→Ring R)
  open IsOrderedCommRingMono ιOCRMono
  open Exponentiation (OrderedCommRing→CommRing R)

  private
    reflect≤ = isOrderedCommRingMono→reflect≤ ιOCRMono
    RCR = OrderedCommRing→CommRing R

  ι₀₊ : ℕ → ⟨ R ⟩
  ι₀₊ = ι ∘ pos

  ι₊₁ : ℕ₊₁ → ⟨ R ⟩
  ι₊₁ = ι ∘ pos ∘ ℕ₊₁→ℕ

  module ℤ↪Reasoning where

    _<·ι[_] : ∀ {x y} z → x < y → x · ι₊₁ z < y · ι₊₁ z
    _<·ι[_] z = _<·[ _ , subst (_< _) pres0 (pres< _ _ (pos<pos tt)) ]

    ι[_]·<_ : ∀ {x y} z → x < y → ι₊₁ z · x < ι₊₁ z · y
    ι[_]·<_ z = [ _ , subst (_< _) pres0 (pres< _ _ (pos<pos tt)) ]·<_

    _≤·ι[_] : ∀ {x y} z → x ≤ y → x · ι₀₊ z ≤ y · ι₀₊ z
    _≤·ι[_] z = _≤·[ _ , subst (_≤ _) pres0 (pres≤ _ _ (pos≤pos tt)) ]

    ι[_]·≤_ : ∀ {x y} z → x ≤ y → ι₀₊ z · x ≤ ι₀₊ z · y
    ι[_]·≤_ z = [ _ , subst (_≤ _) pres0 (pres≤ _ _ (pos≤pos tt)) ]·≤_

  open ℤ↪Reasoning

  ι0· : ∀ x → ι 0 · x ≡ 0r
  ι0· x = congL _·_ pres0 ∙ 0LeftAnnihilates x

  ι1· : ∀ x → ι 1 · x ≡ x
  ι1· x = congL _·_ pres1 ∙ ·IdL x

  ιsuc : ∀ n → ι (sucℤ n) ≡ 1r + ι n
  ιsuc n = cong ι (ℤ.sucℤ≡1+ n) ∙∙ pres+ 1 n ∙∙ congL _+_ pres1

  ιsuc· : ∀ n x → ι (sucℤ n) · x ≡ x + ι n · x
  ιsuc· n x = congL _·_ (ιsuc n) ∙∙ ·DistL+ _ _ x ∙∙ congL _+_ (·IdL x)

  0<ι₊₁ : ∀ a → 0r < ι₊₁ a
  0<ι₊₁ _ = subst (_< ι _) pres0 $ pres< 0 _ (pos<pos tt)

  0<ι→0< : ∀ a → 0r < ι a → 0 ℤ.< a
  0<ι→0< a = ℤ.recompute< ∘ reflect< _ _ ∘ subst (_< ι a) (sym pres0)

  0≤ι₊ : ∀ a → 0r ≤ ι₊₁ a
  0≤ι₊ = <-≤-weaken 0r _ ∘ 0<ι₊₁

  0≤ι₀₊ : ∀ a → 0r ≤ ι₀₊ a
  0≤ι₀₊ _ = subst (_≤ ι _) pres0 $ pres≤ 0 _ (pos≤pos tt)

  0≤ι→0≤ : ∀ a → 0r ≤ ι a → 0 ℤ.≤ a
  0≤ι→0≤ a = ℤ.recompute≤ ∘ reflect≤ _ _ ∘ subst (_≤ ι a) (sym pres0)

  isArchimedean : Type (ℓ-max ℓ ℓ')
  isArchimedean = ∀ x y → 0r < y → ∃[ k ∈ ℤ ] x < ι k · y

  isPropIsArchimedean : isProp isArchimedean
  isPropIsArchimedean = isPropΠ3 λ _ _ _ → squash₁

  ^ℕ≡^ : ∀ m n → ι₀₊ (m ℕ.^ n) ≡ ι₀₊ m ^ n
  ^ℕ≡^ m zero    = pres1
  ^ℕ≡^ m (suc n) = pres· (pos m) (pos (m ℕ.^ n)) ∙ congR _·_ (^ℕ≡^ m n)

  module BernoulliIneq where
    0≤1+ : ∀ x → 0r ≤ 1r + x → ∀ n → 1r + ι₀₊ n · x ≤ (1r + x) ^ n
    0≤1+ x 0≤1+x zero    = subst (_≤ 1r) (sym (congR _+_ (ι0· x) ∙ +IdR _)) (is-refl 1r)
    0≤1+ x 0≤1+x (suc n) = begin≤
      1r + ι₀₊ (suc n) · x                 ≡→≤⟨ congR _+_ (ιsuc· _ x) ∙ +Assoc 1r x _ ⟩
      1r + x + ι₀₊ n · x                     ≤⟨ ≤SumLeftNonNeg _ _ 0≤rx² ⟩
      1r + x + ι₀₊ n · x + ι₀₊ n · (x · x) ≡→≤⟨ solve! RCR ⟩
      (1r + x) · (1r + ι₀₊ n · x)            ≤⟨ [ 1r + x , 0≤1+x ]·≤ 0≤1+ x 0≤1+x n ⟩
      (1r + x) · (1r + x) ^ n                ◾
      where
        0≤rx² : 0r ≤ ι₀₊ n · (x · x)
        0≤rx² = subst (_≤ ι₀₊ n · (x · x)) (solve! RCR) (ι[ n ]·≤ 0≤² x)

    0≤ : ∀ x → 0r ≤ x → ∀ n → 1r + ι₀₊ n · (x - 1r) ≤ x ^ n
    0≤ x 0≤x n = subst (1r + ι₀₊ n · (x - 1r) ≤_) (cong (_^ n) (solve! RCR))
      (0≤1+ (x - 1r) (subst (0r ≤_) (solve! RCR) 0≤x) n)

open ℤ↪Theory public using (module ℤ↪Reasoning)
