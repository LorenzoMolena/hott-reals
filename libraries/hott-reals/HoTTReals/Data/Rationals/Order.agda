module HoTTReals.Data.Rationals.Order where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Data.Fast.Int as ℤ
import Cubical.Data.Fast.Int.Order as ℤ
open import Cubical.Data.Nat.Properties as ℕ
import Cubical.Data.Nat.Order as ℕ
open import Cubical.Data.Nat.Order.Inductive
open import Cubical.Data.NatPlusOne
open import Cubical.Data.Rationals
open import Cubical.Data.Rationals.Order
open import Cubical.Data.Sum

dichotomyℚ : ∀ x y → (x ≤ y) ⊎ (y < x)
dichotomyℚ x y with x ≟ y
... | lt x<y = inl (<Weaken≤ _ _ x<y)
... | eq x≡y = inl (≡Weaken≤ _ _ x≡y)
... | gt x>y = inr x>y

≤ℕ→⁻¹≥⁻¹ : ∀ {m n} → m ℕ.≤ n → [ 1 / 1+ n ] ≤ [ 1 / 1+ m ]
≤ℕ→⁻¹≥⁻¹ = recompute≤ ∘ pos≤pos ∘ ≤→≤ᵗ ∘ subst2 ℕ._≤_ (sym (+-zero _)) (sym (+-zero _))

<ℕ→⁻¹>⁻¹ : ∀ {m n} → m ℕ.< n → [ 1 / 1+ n ] < [ 1 / 1+ m ]
<ℕ→⁻¹>⁻¹ = recompute< ∘ pos<pos ∘ <→<ᵗ ∘ subst2 ℕ._<_ (sym (+-zero _)) (sym (+-zero _))

≤ℕ→≤ℚ : ∀ {m n} → m ℕ.≤ n → [ pos m / 1 ] ≤ [ pos n / 1 ]
≤ℕ→≤ℚ = ≤ℤ→≤ℚ _ _ 1 ∘ ℤ.pos≤pos ∘ ≤→≤ᵗ

<ℕ→<ℚ : ∀ {m n} → m ℕ.< n → [ pos m / 1 ] < [ pos n / 1 ]
<ℕ→<ℚ = <ℤ→<ℚ _ _ 1 ∘ ℤ.pos<pos ∘ <→<ᵗ
