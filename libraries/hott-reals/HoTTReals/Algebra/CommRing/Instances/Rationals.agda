module HoTTReals.Algebra.CommRing.Instances.Rationals where

open import Cubical.Foundations.Prelude

open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Fast.Int
open import Cubical.Algebra.CommRing.Instances.Rationals

open import Cubical.Data.Fast.Int as ℤ
open import Cubical.Data.NatPlusOne
open import Cubical.Data.Rationals

open IsCommRingHom
ℤ→ℚCR : CommRingHom ℤCommRing ℚCommRing
fst ℤ→ℚCR = [_/ 1 ]
snd ℤ→ℚCR .pres0 = refl
snd ℤ→ℚCR .pres1 = refl
snd ℤ→ℚCR .pres· = λ x y   → refl
snd ℤ→ℚCR .pres+ = λ x y i → [ ℤ.·IdR x (~ i) ℤ.+ ℤ.·IdR y (~ i) / 1 ]
snd ℤ→ℚCR .pres- = λ x i   → [ ℤ.-1·x≡-x x (~ i) / 1 ]
