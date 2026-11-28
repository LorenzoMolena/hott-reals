{- Cubical.Data.Nat.Logarithm will need to be updated, redefing logℕ as done below -}
module HoTTReals.Data.Nat.Logarithm where

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order.Inductive
open import Cubical.Data.Nat.Logarithm hiding (log) renaming (logℕ to logℕ')

module _ (m : ℕ) {2≤m : 2 ≤ᵗ m} (n : ℕ) {1≤n : 1 ≤ᵗ n} where
  logℕ : (m : ℕ) {2≤m : 2 ≤ᵗ m} (n : ℕ) {1≤n : 1 ≤ᵗ n} → Logℕ m n
  logℕ (suc (suc m')) (suc n') = logℕ' m' n'
  open Logℕ (logℕ m {2≤m} n {1≤n}) public
