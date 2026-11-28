{-# OPTIONS -WnoUnsupportedIndexedMatch #-}
module HoTTReals.Data.Fast.Int.Order where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.Univalence

open import Cubical.Data.Fast.Int
open import Cubical.Data.Fast.Int.Order

open import Cubical.Data.Nat.Order as ℕ using ()
open import Cubical.Data.Nat.Order.Inductive as ℕ

private
  variable
    m n : ℤ

pred<→≤ : predℤ m < n → m ≤ n
pred<→≤ = recompute≤ ∘ subst (_≤ _) (sucPred _) ∘ <→suc≤

≤→pred< : m ≤ n → predℤ m < n
≤→pred< = suc≤→< ∘ recompute≤ ∘ subst (_≤ _) (sym (sucPred _))

pred<≃≤ : (predℤ m < n) ≃ (m ≤ n)
pred<≃≤ = propBiimpl→Equiv isProp< isProp≤ pred<→≤ ≤→pred<

pred<≡≤ : (predℤ m < n) ≡ (m ≤ n)
pred<≡≤ = ua pred<≃≤

≤pred→< : m ≤ predℤ n → m < n
≤pred→< = recompute< ∘ subst (_ <_) (sucPred _) ∘ ≤→<suc

<→≤pred : m < n → m ≤ predℤ n
<→≤pred = <suc→≤ ∘ recompute< ∘ subst (_ <_) (sym (sucPred _))

≤pred≃< : (m ≤ predℤ n) ≃ (m < n)
≤pred≃< = propBiimpl→Equiv isProp≤ isProp< ≤pred→< <→≤pred

≤pred≡< : (m ≤ predℤ n) ≡ (m < n)
≤pred≡< = ua ≤pred≃<

≤ℕ→≤ℤ : ∀ m n → m ℕ.≤ n → pos m ≤ pos n
≤ℕ→≤ℤ _ _ = recompute≤ ∘ pos≤pos ∘ ≤→≤ᵗ

pos≤pos→≤ᵗ : ∀ {m n} → pos m ≤ pos n → m ≤ᵗ n
pos≤pos→≤ᵗ (pos≤pos p) = p

pos<pos→<ᵗ : ∀ {m n} → pos m < pos n → m <ᵗ n
pos<pos→<ᵗ (pos<pos p) = p

<ℕ→<ℤ : ∀ m n → m ℕ.< n → pos m < pos n
<ℕ→<ℤ _ _ = recompute< ∘ pos<pos ∘ <→<ᵗ
