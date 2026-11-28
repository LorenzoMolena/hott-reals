module HoTTReals.Algebra.OrderedField.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.CommRing
open import Cubical.Algebra.HeytingField
open import Cubical.Algebra.OrderedField.Base
import Cubical.Algebra.OrderedField.Properties as ❒

private
  variable
    ℓ ℓ' : Level

module _ (F' : OrderedField ℓ ℓ') where
  private
    F = fst F'
    FOCR = OrderedField→OrderedCommRing F'
    FCR  = OrderedField→CommRing F'

  open module OrderedFieldReasoning = ❒.OrderedFieldReasoning F'

  open OrderedFieldStr (snd F')
  open HeytingFieldStr (snd (OrderedField→HeytingField F')) using (_#_)

  open Exponentiation FCR

  module OrderedFieldTheory where
    open ❒.OrderedFieldTheory F'

    0<→⁻¹Flip≤ : (x y : F) ⦃ _ : x # 0f ⦄ ⦃ _ : y # 0f ⦄ → 0f < x → x ≤ y → y ⁻¹ ≤ x ⁻¹
    0<→⁻¹Flip≤ x y 0<x x≤y = ·CancelL≤ _ _ (x · y)
      (subst (_< _) (0LeftAnnihilates y) (·MonoR< _ _ _ (<-≤-trans _ _ _ 0<x x≤y) 0<x))
      (subst2 _≤_ (sym (·R/ x y)) (sym (·L/ x y)) x≤y)

    0<→⁻¹Flip≤' : (x y : F) ⦃ _ : x # 0f ⦄ ⦃ _ : y # 0f ⦄ → 0f < y → y ⁻¹ ≤ x ⁻¹ → x ≤ y
    0<→⁻¹Flip≤' x y 0<y y⁻¹≤x⁻¹ = subst2 _≤_
      (isInvol⁻¹ x ⦃ r⁻¹∈Rˣ = #0→isInv (x ⁻¹) (x ⁻¹#0) ⦄)
      (isInvol⁻¹ y ⦃ r⁻¹∈Rˣ = #0→isInv (y ⁻¹) (y ⁻¹#0) ⦄)
      (0<→⁻¹Flip≤ _ _ ⦃ y ⁻¹#0 ⦄ ⦃ x ⁻¹#0 ⦄ (0<→0<⁻¹ y 0<y) y⁻¹≤x⁻¹)

    /≤→≤·R : ∀ (x y z : F) ⦃ _ : y # 0f ⦄ → 0f < y → x / y ≤ z → x ≤ z · y
    /≤→≤·R _ _ _ = (subst (_≤ _) (divideMultiply _ _) ∘_) ∘ ·MonoR≤ _ _ _ ∘ <-≤-weaken _ _

    /≤→≤·L : ∀ (x y z : F) ⦃ _ : y # 0f ⦄ → 0f < y → x / y ≤ z → x ≤ y · z
    /≤→≤·L _ _ _ = (subst (_ ≤_) (·Comm _ _) ∘_) ∘ /≤→≤·R _ _ _

    /<→<·R : ∀ (x y z : F) ⦃ _ : y # 0f ⦄ → 0f < y → x / y < z → x < z · y
    /<→<·R _ _ _ = (subst (_< _) (divideMultiply _ _) ∘_) ∘ ·MonoR< _ _ _

    /<→<·L : ∀ (x y z : F) ⦃ _ : y # 0f ⦄ → 0f < y → x / y < z → x < y · z
    /<→<·L _ _ _ = (subst (_ <_) (·Comm _ _) ∘_) ∘ /<→<·R _ _ _

    ≤/→·R≤ : ∀ (x y z : F) ⦃ _ : z # 0f ⦄ → 0f < z → x ≤ y / z → x · z ≤ y
    ≤/→·R≤ _ _ _ = (subst (_ ≤_) (divideMultiply _ _) ∘_) ∘ ·MonoR≤ _ _ _ ∘ <-≤-weaken _ _

    ≤/→·L≤ : ∀ (x y z : F) ⦃ _ : z # 0f ⦄ → 0f < z → x ≤ y / z → z · x ≤ y
    ≤/→·L≤ _ _ _ = (subst (_≤ _) (·Comm _ _) ∘_) ∘ ≤/→·R≤ _ _ _

    </→·R< : ∀ (x y z : F) ⦃ _ : z # 0f ⦄ → 0f < z → x < y / z → x · z < y
    </→·R< _ _ _ = (subst (_ <_) (divideMultiply _ _) ∘_) ∘ ·MonoR< _ _ _

    </→·L< : ∀ (x y z : F) ⦃ _ : z # 0f ⦄ → 0f < z → x < y / z → z · x < y
    </→·L< _ _ _ = (subst (_< _) (·Comm _ _) ∘_) ∘ </→·R< _ _ _

  open OrderedFieldTheory

  module Positive
    (0<+Closed : (x y : F) → 0f < x → 0f < y → 0f < x + y)
    (0<·Closed : (x y : F) → 0f < x → 0f < y → 0f < x · y)
    where
    open ❒.Positive F' 0<+Closed 0<·Closed

    0≤₊ : ∀ x → 0f ≤ ⟨ x ⟩₊
    0≤₊ = <-≤-weaken 0f _ ∘ snd

    ⁻¹Flip≤₊ : ∀ x y → x ≤₊ y → y ⁻¹₊ ≤₊ x ⁻¹₊
    ⁻¹Flip≤₊ x y = 0<→⁻¹Flip≤ ⟨ x ⟩₊ ⟨ y ⟩₊ (snd x)

    ⁻¹Flip≤₊' : ∀ x y → y ⁻¹₊ ≤₊ x ⁻¹₊ → x ≤₊ y
    ⁻¹Flip≤₊' x y = 0<→⁻¹Flip≤' ⟨ x ⟩₊ ⟨ y ⟩₊ (snd y)

    /₊≤→≤·R : ∀ x y z → x /₊ y ≤ z → x ≤ z · ⟨ y ⟩₊
    /₊≤→≤·R _ y _ = /≤→≤·R _ (fst y) _ (snd y)

    /₊≤→≤·L : ∀ x y z → x /₊ y ≤ z → x ≤ ⟨ y ⟩₊ · z
    /₊≤→≤·L _ y _ = /≤→≤·L _ (fst y) _ (snd y)

    /₊<→<·R : ∀ x y z → x /₊ y < z → x < z · ⟨ y ⟩₊
    /₊<→<·R _ y _ = /<→<·R _ (fst y) _ (snd y)

    /₊<→<·L : ∀ x y z → x /₊ y < z → x < ⟨ y ⟩₊ · z
    /₊<→<·L _ y _ = /<→<·L _ (fst y) _ (snd y)

    ≤/₊→·R≤ : ∀ x y z → x ≤ y /₊ z → x · ⟨ z ⟩₊ ≤ y
    ≤/₊→·R≤ _ _ z = ≤/→·R≤ _ _ (fst z) (snd z)

    ≤/₊→·L≤ : ∀ x y z → x ≤ y /₊ z → ⟨ z ⟩₊ · x ≤ y
    ≤/₊→·L≤ _ _ z = ≤/→·L≤ _ _ (fst z) (snd z)

    </₊→·R< : ∀ x y z → x < y /₊ z → x · ⟨ z ⟩₊ < y
    </₊→·R< _ _ z = </→·R< _ _ (fst z) (snd z)

    </₊→·L< : ∀ x y z → x < y /₊ z → ⟨ z ⟩₊ · x < y
    </₊→·L< _ _ z = </→·L< _ _ (fst z) (snd z)
