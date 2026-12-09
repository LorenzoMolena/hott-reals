{-# OPTIONS -WnoUnsupportedIndexedMatch #-}
module HoTTReals.Relation.Premetric.Instances.ArchimedeanField.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.SIP
open import Cubical.Foundations.Transport

open import Cubical.Algebra.ArchimedeanField.Base
import Cubical.Algebra.ArchimedeanField.Properties as ❒
open import HoTTReals.Algebra.ArchimedeanField.Properties
open import HoTTReals.Algebra.OrderedAbGroup.Base
open import HoTTReals.Algebra.OrderedAbGroup.Properties

open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Rationals.Positive
open import Cubical.Data.Sigma
open import Cubical.Data.Vec
open import Cubical.Data.Vec.NAry

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Monad

open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Mappings
open import Cubical.Relation.Premetric.Instances.Function
open import HoTTReals.Relation.Premetric.Instances.Function
open import Cubical.Relation.Premetric.Instances.Rationals
import Cubical.Relation.Premetric.Instances.ArchimedeanField as ❒

open import Cubical.Tactics.CommRingSolver

open PremetricStr

private
  variable
    ℓA ℓA' : Level

module AFSpaceProperties (A : ArchimedeanField ℓA ℓA') where
  private ACR = ArchimedeanField→CommRing A

  open ArchimedeanFieldStr (snd A)
  open ❒.ArchimedeanFieldTheory A
  open ❒.ArchimedeanFieldReasoning A
  open ArchimedeanFieldTheory A
  open ❒.AFSpace A renaming (ArchimedeanField→PremetricSpace to APrSpace)
  open ❒.AFSpaceProperties A

  open IsIsometry
  open IsNonExpansive
  open IsLipschitzWith
  open MakeNAryNE

  -ⁿ : NE[ APrSpace , APrSpace ]
  fst -ⁿ = -_
  snd -ⁿ .pres≈ _ _ ε = subst (_< ι₊ ε) $ abs-Comm _ _ ∙_ $ cong abs $ solve! ACR

  +ⁿ : 2 AryNE[ APrSpace , APrSpace ]
  +ⁿ = MakeNAryNE.go +BinaryNE where
    +BinaryNE : MakeNAryNE 2 APrSpace APrSpace
    +BinaryNE .fun = _+_
    +BinaryNE .ne≈ .fst  x       .pres≈ _ _ ε = subst (_< ι₊ ε) $ cong abs $ solve! ACR
    +BinaryNE .ne≈ .snd (x ∷ []) .pres≈ _ _ ε = subst (_< ι₊ ε) $ cong abs $ solve! ACR

  bounded→isLipschitz[_]· : (x : ⟨ A ⟩) → (L : ℚ₊) → abs x ≤ ι₊ L
                          → IsLipschitzWith (snd APrSpace) (x ·_) (snd APrSpace) L
  bounded→isLipschitz[ x ]· L ∣x∣≤L .pres≈ y z ε ∣x-y∣<ε = begin<
    abs (x · y - x · z) ≡→≤⟨ cong abs (solve! ACR) ∙ abs· x (y - z) ⟩
    abs x · abs (y - z)   ≤⟨ ∣x∣≤L ≤·[ abs (y - z) , 0≤abs _ ] ⟩
    ι₊ L · abs (y - z)    <⟨ ι[ L ]·< ∣x-y∣<ε ⟩
    ι₊ L · ι₊ ε         ≡→≤⟨ sym $ ιpres· ⟨ L ⟩₊ ⟨ ε ⟩₊ ⟩
    ι₊ (L ·₊ ε)           ◾

  [_]·ᴸ : ⟨ A ⟩ → L[ APrSpace , APrSpace ]
  fst [ x ]·ᴸ = x ·_
  snd [ x ]·ᴸ =
    PT.map (map-snd $ bounded→isLipschitz[ x ]· _ ∘ <-≤-weaken _ _) (0≤→∃ℚ₊> _ (0≤abs x))

-- TO DO
{-
  ⊔ⁿ : 2 AryNE[ APrSpace , APrSpace ]
  ⊔ⁿ = MakeNAryNE.go ⊔BinaryNE where
    ⊔BinaryNE : MakeNAryNE 2 APrSpace APrSpace
    ⊔BinaryNE .fun = _⊔_
    ⊔BinaryNE .ne≈ .fst  x₁       .pres≈ y z ε = ≤-<-trans _ _ _ {! absΔ⊓≤L ? ? ?  !}
    ⊔BinaryNE .ne≈ .snd (x₂ ∷ []) .pres≈ y z ε = {!   !}

    -- ∣ y - z ∣ < ε
    -- ∣ max x₁ y - max x₁ z ∣ = ∣ max x₁ (y - z) ∣
    --  < max x₁ -ε
-- -}
