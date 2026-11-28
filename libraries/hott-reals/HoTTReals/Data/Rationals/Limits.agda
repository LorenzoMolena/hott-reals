{- TO DO : add more elimits, clean up the example module -}
module HoTTReals.Data.Rationals.Limits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function

open import Cubical.Algebra.ArchimedeanField.Instances.Rationals
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Rationals
open import Cubical.Algebra.OrderedCommRing.Instances.Rationals
open import HoTTReals.Algebra.OrderedCommRing.Instances.Rationals
open import HoTTReals.Algebra.OrderedCommRing.Properties
open import HoTTReals.Algebra.OrderedCommRing.PropertiesWithInt
open import Cubical.Algebra.OrderedField.Properties as ❒
open import Cubical.Algebra.OrderedField.Instances.Rationals

open import Cubical.Data.Fast.Int.Base as ℤ hiding (_+_ ; -_ ; _-_ ; _·_ ; abs)
import Cubical.Data.Fast.Int.Order as ℤ
open import HoTTReals.Data.Fast.Int.Order as ℤ
open import Cubical.Data.Nat.Base as ℕ hiding (_+_ ; _·_ ; _^_)
open import Cubical.Data.Nat.Order.Inductive
open import HoTTReals.Data.Nat.Logarithm
open import Cubical.Data.NatPlusOne using (1+_)
open import Cubical.Data.Rationals as ℚ
open import HoTTReals.Data.Rationals.Floor
open import Cubical.Data.Rationals.Order
open import HoTTReals.Data.Rationals.Order
open import Cubical.Data.Rationals.Positive
open import HoTTReals.Data.Rationals.Positive
open import Cubical.Data.Sigma
open import Cubical.Data.Sum

open import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Relation.Binary.Order.Poset.Mappings

open import Cubical.Relation.Premetric
open import HoTTReals.Relation.Premetric.Instances.ArchimedeanField
open import Cubical.Relation.Premetric.Instances.Rationals

open PremetricTheory ℚPrSpace
open OrderedCommRingTheory ℚOrderedCommRing using (0≤→^MonoR≤₊)
open OrderedFieldTheory ℚOrderedField hiding (_/_)
open OrderedFieldReasoning ℚOrderedField
open AFSpaceProperties ℚArchimedeanField
open Exponentiation ℚCommRing
open ℤ↪Theory ℚOrderedCommRing ℤ↪ℚOCR

open IsAntitone

1/⟶0 : isLimitSeq (λ n → [ 1 / 1+ n ]) 0
1/⟶0 = ∃ℕseq<→isLimit0 $ ∣_∣₁ ∘ Σℕ1/< module 1/⟶0 where
  open DecreasingNonNegativeSeq _ (λ _ → pos≤pos tt) (isantitone λ _ _ → ≤ℕ→⁻¹≥⁻¹)

  Σℕ1/< : ∀ ε → Σ[ N ∈ ℕ ] ([ 1 / 1+ N ]₊ <₊ ε)
  Σℕ1/< ε .fst = floor₊ℕ (ε ⁻¹₊)
  Σℕ1/< ε .snd = ⁻¹Flip<₊' [ 1 / 1+ _ ]₊ ε $ <₊1+floor₊ℕ (ε ⁻¹₊)

module _ (x : ℚ₊) where
  module UsingBernoulliIneq (1< : 1 <₊ x) where

    1<→Σℕ^≥ : ∀ M → Σ[ N ∈ ℕ ] M ≤₊ x ₊^ N
    1<→Σℕ^≥ M with dichotomyℚ ⟨ M ⟩₊ 1
    ... | inl M≤1 = 0 , M≤1
    ... | inr 1<M = proof where
      x-1 = [ x -₊ 1 ]⟨ 1< ⟩
      M-1 = [ M -₊ 1 ]⟨ 1<M ⟩
      q   = M-1 ₊/₊ x-1

      proof : Σ[ N ∈ ℕ ] M ≤₊ x ₊^ N
      proof .fst = ceil₊ℕ (M-1 ₊/₊ x-1)
      proof .snd = let N = proof .fst in begin≤
        ⟨ M ⟩₊              ≡→≤⟨ sym $ ℚ.+Comm 1 (M -₊ 1) ∙ minusPlus₊ M 1 ⟩
        1 + (M -₊ 1)         ≤⟨ [ 1 ]+≤ /₊≤→≤·R (M -₊ 1) x-1 (ι₀₊ N) (≤₊ceil₊ℕ₊₁ q) ⟩
        1 + ι₀₊ N · ⟨ x-1 ⟩₊  ≤⟨ BernoulliIneq.0≤ ⟨ x ⟩₊ (0≤₊ x) N ⟩
        ⟨ x ₊^ N ⟩₊           ◾

  module Using⌊logℕ⌋ (2≤ : 2 ≤₊ x) where
    private
      2≤⌊x⌋ : 2 ≤ᵗ floor₊ℕ x
      2≤⌊x⌋ = pos≤pos→≤ᵗ (subst (2 ℤ.≤_) (sym (floor₊ℕ≡floor₊ℤ x)) (fst (ι⊣⌊⌋ 2 _) 2≤))

    2≤→Σℕ^> : ∀ M → Σ[ N ∈ ℕ ] M <₊ x ₊^ N
    2≤→Σℕ^> M .fst = suc $ log (floor₊ℕ x) {2≤⌊x⌋} (ceil₊ℕ M)
    2≤→Σℕ^> M .snd = let N = 2≤→Σℕ^> M .fst in begin<
      ⟨ M ⟩₊                           ≤⟨ ≤₊ceil₊ℕ₊₁ M ⟩
      [ pos (ceil₊ℕ M) / 1 ]          <⟨ <ℕ→<ℚ (<^1+log (floor₊ℕ x) (ceil₊ℕ M)) ⟩
      [ pos (floor₊ℕ x ℕ.^ N) / 1 ] ≡→≤⟨ ^ℕ≡^ (floor₊ℕ x) N ⟩
      [ pos (floor₊ℕ x) / 1 ] ^ N     ≤⟨ 0≤→^MonoR≤₊ N (pos≤pos tt) (floor₊ℕ≤ x) ⟩
      ⟨ x ⟩₊ ^ N                       ◾

module Limₙ⟶∞[_ⁿ] where

  module _ (x : ℚ₊) (≤½ : x ≤₊ [ 1 / 2 ]₊) where
    private
      ΣNxᴺ> = Using⌊logℕ⌋.2≤→Σℕ^> (x ⁻¹₊) (⁻¹Flip≤₊ x [ 1 / 2 ]₊ ≤½) ∘ _⁻¹₊

    ≤½→Σℕ^< : ∀ ε → Σ[ N ∈ ℕ ] x ₊^ N <₊ ε
    ≤½→Σℕ^< ε .fst = ΣNxᴺ> ε .fst
    ≤½→Σℕ^< ε .snd = ⁻¹Flip<₊' _ ε $ uncurry (subst<R ∘ ₊^-⁻¹₊ x) $ ΣNxᴺ> ε

    ≤½→⟶0 : isLimitSeq (λ n → ⟨ x ₊^ n ⟩₊) 0
    ≤½→⟶0 = ∃ℕseq<→isLimit0 $ ∣_∣₁ ∘ ≤½→Σℕ^< where
      open DecreasingNonNegativeSeq _ (flip (0≤→0≤^ _) (0≤₊ x)) (
        isantitone λ _ _ → ∈[0,1]→^AntimonoL≤ _ (0≤₊ x) $ isTrans≤ _ _ 1 ≤½ (pos≤pos tt))

  module _ (x : ℚ₊) (<1 : x <₊ 1) where
    private
      ΣNxᴺ≥ = UsingBernoulliIneq.1<→Σℕ^≥ (x ⁻¹₊) (⁻¹Flip<₊ x [ 1 / 1 ]₊ <1) 2

    <1→Σℕ^≤½ : Σ[ N ∈ ℕ ] x ₊^ N ≤₊ [ 1 / 2 ]₊
    <1→Σℕ^≤½ .fst = ΣNxᴺ≥ .fst
    <1→Σℕ^≤½ .snd = ⁻¹Flip≤₊' _ [ 1 / 2 ]₊ $ uncurry (subst≤R ∘ ₊^-⁻¹₊ x) $ ΣNxᴺ≥

    Σℕ½^< : ∀ ε → Σ[ N ∈ ℕ ] [ 1 / 2 ]₊ ₊^ N <₊ ε
    Σℕ½^< = ≤½→Σℕ^< [ 1 / 2 ]₊ (pos≤pos tt)

    <1→Σℕ^< : ∀ ε → Σ[ N ∈ ℕ ] x ₊^ N <₊ ε
    <1→Σℕ^< ε with dichotomyℚ ⟨ x ⟩₊ [ 1 / 2 ]
    ... | inl x≤½ = ≤½→Σℕ^< x x≤½ ε
    ... | inr _   = proof where

      m = <1→Σℕ^≤½ .fst ; k = Σℕ½^< ε .fst

      proof : Σ[ N ∈ ℕ ] x ₊^ N <₊ ε
      proof .fst = m ℕ.· k
      proof .snd = begin<
        ⟨ x ₊^ (m ℕ.· k) ⟩₊ ≡→≤⟨ ^-rdist-·ℕ ⟨ x ⟩₊ m k ⟩
        ⟨ (x ₊^ m) ₊^ k ⟩₊    ≤⟨ 0≤→^MonoR≤₊ k (0≤₊ (x ₊^ m)) (<1→Σℕ^≤½ .snd) ⟩
        [ 1 / 2 ] ^ k        <⟨ Σℕ½^< ε .snd ⟩
        ⟨ ε ⟩₊               ◾

    <1→⟶0 : isLimitSeq (λ n → ⟨ x ₊^ n ⟩₊) 0
    <1→⟶0 = ∃ℕseq<→isLimit0 $ ∣_∣₁ ∘ <1→Σℕ^< where
      open DecreasingNonNegativeSeq _ (flip (0≤→0≤^ _) (0≤₊ x)) (
        isantitone λ _ _ → ∈[0,1]→^AntimonoL≤ ⟨ x ⟩₊ (0≤₊ x) $ <Weaken≤ _ _ <1)

module Example where
  -- MATLAB eps
  ε : ℚ₊
  ε = [ 1 / 4503599627370496 ]₊ -- = 2⁻⁵²

  -- input
  x : ℚ₊
  x = [ 99999999 / 200000000 ]₊ -- ≈ ½

  -- proof that x ≤ ½ (which is trivial to check, since they are both closed terms)
  x≤½ : x ≤₊ [ 1 / 2 ]₊
  x≤½ = pos≤pos tt

  -- exponent N such that x ᴺ < ε
  exponent : ℕ
  exponent = Limₙ⟶∞[_ⁿ].≤½→Σℕ^< x x≤½ ε .fst

  -- the exponent is computed instantly
  _ : exponent ≡ 53
  _ = refl

  ∣exponent∣₁ : ∥ ℕ ∥₁
  ∣exponent∣₁ = PT.map fst (Limₙ⟶∞[_ⁿ].≤½→⟶0 x x≤½ ε)

  -- we can even extract the exponent from the proof, and it still compute instantly
  _ : ∣exponent∣₁ ≡ ∣ 53 ∣₁
  _ = refl

  -- Case ½<y<1:
  y : ℚ₊
  y = [ 19876 / 20000 ]₊ -- ≈ 1

  -- proof that y < 1 (again, trivial to check)
  y<1 : y <₊ 1
  y<1 = pos<pos tt

  _ : PT.map fst (Limₙ⟶∞[_ⁿ].<1→⟶0 y y<1 ε) ≡ ∣ 8533 ∣₁
  _ = refl
