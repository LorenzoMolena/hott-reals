module HoTTReals.Data.Rationals.Positive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.OrderedField.Instances.Rationals
open import HoTTReals.Algebra.OrderedField.Properties

open import Cubical.Data.Fast.Int as ℤ
import Cubical.Data.Fast.Int.Order as ℤ
open import Cubical.Data.Nat
open import Cubical.Data.NatPlusOne
open import Cubical.Data.Rationals
open import HoTTReals.Data.Rationals.Floor
open import Cubical.Data.Rationals.Order
open import Cubical.Data.Rationals.Positive
open import Cubical.Data.Sigma

open Positive ℚOrderedField 0<+Closed 0<·Closed public

floor₊ℤ : ℚ₊ → ℤ
floor₊ℤ = ⌊_⌋ ∘ fst

ceil₊ℤ : ℚ₊ → ℤ
ceil₊ℤ = ⌈_⌉ ∘ fst

0≤floor₊ℤ : ∀ q → 0 ℤ.≤ floor₊ℤ q
0≤floor₊ℤ = uncurry 0≤→0≤⌊⌋ ∘ map-snd (<Weaken≤ 0 _)

0<ceil₊ℤ : ∀ q → 0 ℤ.< ceil₊ℤ q
0<ceil₊ℤ = uncurry 0<→0<⌈⌉

floor₊ℕ : ℚ₊ → ℕ
floor₊ℕ = fst ∘ ℤ.≤→Σℕ ∘ 0≤floor₊ℤ

ceil₊ℕ₊₁ : ℚ₊ → ℕ₊₁
ceil₊ℕ₊₁ = 1+_ ∘ fst ∘ ℤ.<→Σℕ ∘ 0<ceil₊ℤ

ceil₊ℕ : ℚ₊ → ℕ
ceil₊ℕ = suc ∘ fst ∘ ℤ.<→Σℕ ∘ 0<ceil₊ℤ

floor₊ℕ≡floor₊ℤ : ∀ q → pos (floor₊ℕ q) ≡ floor₊ℤ q
floor₊ℕ≡floor₊ℤ = snd ∘ ℤ.≤→Σℕ ∘ 0≤floor₊ℤ

ceil₊ℕ≡ceil₊ℤ : ∀ q → pos (ceil₊ℕ q) ≡ ceil₊ℤ q
ceil₊ℕ≡ceil₊ℤ = snd ∘ ℤ.<→Σℕ ∘ 0<ceil₊ℤ

ceil₊ : ℚ₊ → ℚ₊
ceil₊ q .fst = [ ceil₊ℤ q / 1 ]
ceil₊ q .snd = <ℤ→<ℚ 0 _ 1 (0<ceil₊ℤ q)

floor₊ℕ≤ : ∀ x → [ pos (floor₊ℕ x) / 1 ] ≤ ⟨ x ⟩₊
floor₊ℕ≤ x = subst≤L (sym $ congL [_/_] $ floor₊ℕ≡floor₊ℤ x) $ ⌊⌋≤ ⟨ x ⟩₊

<₊1+floor₊ℕ : ∀ x → x <₊ [ 1+ floor₊ℕ x / 1 ]₊
<₊1+floor₊ℕ x = subst<R (sym $ cong ([_/ 1 ] ∘ sucℤ) $ floor₊ℕ≡floor₊ℤ x) $ <suc⌊⌋ ⟨ x ⟩₊

≤₊ceil₊ℕ₊₁ : ∀ x → x ≤₊ [ ceil₊ℕ₊₁ x / 1 ]₊
≤₊ceil₊ℕ₊₁ x = subst≤R (sym $ congL [_/_] $ ceil₊ℕ≡ceil₊ℤ x) $ ≤⌈⌉ ⟨ x ⟩₊

-1+ceil₊ℕ< : ∀ x → [ pos (predℕ (ceil₊ℕ x)) / 1 ] < ⟨ x ⟩₊
-1+ceil₊ℕ< x = subst<L (sym $ cong ([_/ 1 ] ∘ predℤ) $ ceil₊ℕ≡ceil₊ℤ x) $ pred⌈⌉< ⟨ x ⟩₊
