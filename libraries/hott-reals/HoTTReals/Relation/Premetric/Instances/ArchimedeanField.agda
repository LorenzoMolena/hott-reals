module HoTTReals.Relation.Premetric.Instances.ArchimedeanField where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.SIP

open import Cubical.Algebra.ArchimedeanField

open import Cubical.Data.Nat as ℕ
open import Cubical.Data.Sigma

open import Cubical.HITs.PropositionalTruncation.Monad

open import Cubical.Relation.Binary.Order.Poset.Instances.Nat
open import Cubical.Relation.Binary.Order.Poset.Mappings

open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Instances.ArchimedeanField as AF
  hiding (module AFSpaceProperties)

open import Cubical.Tactics.CommRingSolver

private
  variable
    ℓA ℓA' : Level

module AFSpaceProperties (A : ArchimedeanField ℓA ℓA') where
  private
    ACR = ArchimedeanField→CommRing A
    A≤  = ArchimedeanField→Poset A

  open ArchimedeanFieldStr (snd A)
  open ArchimedeanFieldTheory A hiding (_/_)
  open ArchimedeanFieldReasoning A
  open AFSpace A renaming (ArchimedeanField→PremetricSpace to APrSpace)
  open PremetricTheory APrSpace
  open IsAntitone

  module DecreasingNonNegativeSeq
    (s   : ℕ → ⟨ A ⟩)
    (0≤s : ∀ n → 0f ≤ s n)
    (s≤  : IsAntitone (snd ℕ≤Poset) s (snd A≤))
    where

    ∃ℕseq<→isLimit0 : (∀ ε → ∃[ N ∈ ℕ ] (s N < ι₊ ε)) → isLimitSeq s 0f
    ∃ℕseq<→isLimit0 ∃ℕseq< ε = do
      (N , sN<ε) ← ∃ℕseq< ε
      return
        ( N
        , λ n n≤N → begin<
          abs (s n - 0f) ≡→≤⟨ cong abs (solve! ACR) ∙ 0≤→abs≡id (s n) (0≤s n) ⟩
          s n              ≤⟨ s≤ .inv≤ N n n≤N ⟩
          s N              <⟨ sN<ε ⟩
          ι₊ ε            ◾)
