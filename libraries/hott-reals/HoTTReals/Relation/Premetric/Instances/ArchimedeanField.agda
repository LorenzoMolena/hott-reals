{-# OPTIONS -WnoUnsupportedIndexedMatch #-}
module HoTTReals.Relation.Premetric.Instances.ArchimedeanField where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.SIP
open import Cubical.Foundations.Transport

open import Cubical.Algebra.ArchimedeanField

open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc)
open import Cubical.Data.Rationals.Positive
open import Cubical.Data.Vec
open import Cubical.Data.Vec.NAry

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Monad

open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Mappings
open import Cubical.Relation.Premetric.Instances.Function
open import HoTTReals.Relation.Premetric.Instances.Function
import Cubical.Relation.Premetric.Instances.ArchimedeanField as ❒

open import Cubical.Tactics.CommRingSolver

open PremetricStr

private
  variable
    ℓA ℓA' : Level

module AFSpaceProperties (A : ArchimedeanField ℓA ℓA') where
  private ACR = ArchimedeanField→CommRing A

  open ArchimedeanFieldStr (snd A)
  open ArchimedeanFieldTheory A
  open ❒.AFSpace A renaming (ArchimedeanField→PremetricSpace to APrSpace)
  open ❒.AFSpaceProperties A

  open IsIsometry
  open IsNonExpansive
  open MakeMultiNE

  +ⁿ : MultiNE[ APrSpace ∷ APrSpace ∷ [] , APrSpace ]
  +ⁿ = MakeMultiNE.go +BinaryNE where
    +BinaryNE : MakeMultiNE (APrSpace ∷ APrSpace ∷ []) APrSpace
    +BinaryNE .fun = _+_
    +BinaryNE .ne≈ (zero     , _) y .pres≈ _ _ ε = subst (_< _) $ cong abs $ solve! ACR
    +BinaryNE .ne≈ (suc zero , _) x .pres≈ _ _ ε = subst (_< _) $ cong abs $ solve! ACR
