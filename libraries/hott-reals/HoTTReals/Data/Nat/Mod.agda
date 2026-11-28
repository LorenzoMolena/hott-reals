module HoTTReals.Data.Nat.Mod where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Data.Nat
open import Cubical.Data.Nat.Mod
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma

/·≤ : ∀ m n → quotient m / n · n ≤ m
/·≤ m n .fst = remainder m / n
/·≤ m n .snd = congR _+_ (·-comm _ n) ∙ ≡remainder+quotient n m

<suc/· : ∀ m n → m < suc (quotient m / suc n) · suc n
<suc/· m n-1 =
  let
    n = suc n-1 ; _/_ = quotient_/_ ; _%_ = remainder_/_
  in
    m                 ≡<⟨ sym $ ≡remainder+quotient n m ⟩
    m % n + n · m / n ≡<⟨ cong (m % n +_) (·-comm n (m / n)) ⟩
    m % n + m / n · n <≡⟨ <-+ʳ (mod< n-1 m) ⟩
    n + m / n · n     ≡⟨⟩
    suc (m / n) · n   ∎
    where open <-Reasoning
