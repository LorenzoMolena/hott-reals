module HoTTReals.Algebra.OrderedCommRing.Instances.Rationals where

open import Cubical.Foundations.Function

open import HoTTReals.Algebra.CommRing.Instances.Rationals
open import Cubical.Algebra.OrderedCommRing.Morphisms
open import Cubical.Algebra.OrderedCommRing.Instances.Fast.Int
open import Cubical.Algebra.OrderedCommRing.Instances.Rationals

import Cubical.Data.Fast.Int.Order as ℤ
open import Cubical.Data.NatPlusOne using ()
open import Cubical.Data.Rationals as ℚ
open import Cubical.Data.Rationals.Order as ℚ
open import Cubical.Data.Sigma

open IsOrderedCommRingHom
ℤ→ℚOCR : OrderedCommRingHom ℤOrderedCommRing ℚOrderedCommRing
fst ℤ→ℚOCR = [_/ 1 ]
snd ℤ→ℚOCR .isCommRingHom = snd ℤ→ℚCR
snd ℤ→ℚOCR .pres≤         = λ _ _ → ≤ℤ→≤ℚ _ _ 1
snd ℤ→ℚOCR .reflect<      = λ _ _ → ℤ.<-·o-cancel ∘ _<_.prf

open IsOrderedCommRingMono
ℤ↪ℚOCR : OrderedCommRingMono ℤOrderedCommRing ℚOrderedCommRing
fst ℤ↪ℚOCR = [_/ 1 ]
snd ℤ↪ℚOCR .isOrderedCommRingHom = snd ℤ→ℚOCR
snd ℤ↪ℚOCR .pres<                = λ _ _ → <ℤ→<ℚ _ _ 1
