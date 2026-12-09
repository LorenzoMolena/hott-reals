open import Cubical.Foundations.Prelude
open import Cubical.Algebra.ArchimedeanField

module HoTTReals.Relation.Premetric.Instances.ArchimedeanField.Completion {ℓ} ℓ'
  (A : ArchimedeanField ℓ (ℓ-max ℓ ℓ')) where

open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure

open import HoTTReals.Algebra.ArchimedeanField.Properties
open import HoTTReals.Algebra.OrderedAbGroup.Base
open import HoTTReals.Algebra.OrderedAbGroup.Properties

open import Cubical.Relation.Premetric.Mappings
open import HoTTReals.Relation.Premetric.Instances.ArchimedeanField
open import Cubical.Relation.Premetric.Instances.Function
open import HoTTReals.Relation.Premetric.Instances.Function
open import Cubical.Relation.Premetric.Instances.Rationals as ℚ

private
  module A where
    open AFSpace A renaming (ArchimedeanField→PremetricSpace to PrSpace) public
    open AFSpaceProperties A public

open import HoTTReals.Relation.Premetric.Completion.Base (A.PrSpace) renaming (
  ℭ to ⟨ℭA⟩ ; ι to η ; ι-ι to η-η ; ι-lim to η-lim ; lim-ι to lim-η)
open import HoTTReals.Relation.Premetric.Completion.Properties ℓ' (A.PrSpace) renaming (
    ℭPremetricSpace to ℭA ; isInjectiveι to isInjectiveη ; isEmbeddingι to isEmbeddingη
  ; ιᴵ to ηᴵ ; ιⁿ to ηⁿ ; ιᶜ to ηᶜ ; ιᵘᶜ to ηᵘᶜ ; ιᴸ to ηᴸ)
open import HoTTReals.Relation.Premetric.Completion.LiftMappings

open nAry.nAryLiftⁿ {ℓ} {ℓ'} {ℓ-max ℓ ℓ'} {ℓ-max ℓ ℓ'} A.PrSpace ℭA isCompleteℭ
open Liftᴸ {ℓ} {ℓ'} {ℓ-max ℓ ℓ'} {ℓ-max ℓ ℓ'} A.PrSpace ℭA isCompleteℭ
open ∘Properties A.PrSpace

-ⁿ : NE[ ℭA , ℭA ]
-ⁿ = 1 AryLiftNE (ηⁿ ∘NE A.-ⁿ)

+ⁿ : NE[ ℭA , NE[ ℭA , ℭA ]PrSpace ]
+ⁿ = 2 AryLiftNE ((ηⁿ ⁿ∘ⁿ-) ∘NE A.+ⁿ)

[_]·ᴸ : ⟨ A ⟩ → L[ ℭA , ℭA ]
[ x ]·ᴸ = liftL (ηᴸ ∘L A.[ x ]·ᴸ)
