{- WIP : the theorem is proved, but it needs some refactoring -}
module HoTTReals.Relation.Premetric.BanachFixedPoint where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure

open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Rationals renaming (ℚCommRing to ℚCR)
open import Cubical.Algebra.OrderedField
open import Cubical.Algebra.OrderedField.Instances.Rationals

open import Cubical.Data.Nat as ℕ using (ℕ ; zero ; suc ; iter)
import Cubical.Data.Nat.Order as ℕ
open import Cubical.Data.Rationals as ℚ hiding (_+_ ; _·_ ; -_ ; _-_)
open import HoTTReals.Data.Rationals.Limits
import Cubical.Data.Rationals.Order as ℚ
open import Cubical.Data.Rationals.Positive
open import HoTTReals.Data.Rationals.Positive
open import Cubical.Data.Sigma
open import Cubical.Data.Sum

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Monad

open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Mappings

open import Cubical.Relation.Nullary

open import Cubical.Tactics.CommRingSolver

-- open PremetricTheory
open OrderedFieldReasoning ℚOrderedField
open OrderedFieldTheory ℚOrderedField hiding (_/_)

private
  variable
    ℓ ℓM ℓM' ℓN ℓN' : Level

≤-sucPredℕ : ∀ {n} → n ℕ.≤ suc (ℕ.predℕ n)
≤-sucPredℕ {zero}  = ℕ.zero-≤
≤-sucPredℕ {suc n} = ℕ.≤-refl

iterSuc : ∀ {A : Type ℓ} n (f : A → A) → ∀ x → iter (suc n) f x ≡ iter n f (f x)
iterSuc zero    f x = refl
iterSuc (suc n) f x = cong f (iterSuc n f x)

iter+ : ∀ {A : Type ℓ} n m (f : A → A) x → iter (n ℕ.+ m) f x ≡ iter n f (iter m f x)
iter+ zero    m f x = refl
iter+ (suc n) m f x = cong f (iter+ n m f x)

module FixedPoint where
  isFixed : ∀ {ℓ} (A : Type ℓ) (f : A → A) (x : A) → Type ℓ
  isFixed _ f x = f x ≡ x

  isFixed→isFixedIter : ∀ {ℓ} (A : Type ℓ) f x n → isFixed A f x → isFixed A (iter n f) x
  isFixed→isFixedIter _ f x zero    fix = refl
  isFixed→isFixedIter _ f x (suc n) fix = cong f (isFixed→isFixedIter _ f x n fix) ∙ fix

module _
  {A : Type ℓM} {B : Type ℓN}
  (M : PremetricStr ℓM' A)
  (f : A → B)
  (N : PremetricStr ℓN' B)
  where

  isContractionWith : ℚ₊ → Type (ℓ-max (ℓ-max ℓM ℓM') ℓN')
  isContractionWith K = (K <₊ 1₊) × IsLipschitzWith M f N K

  isContraction : Type (ℓ-max (ℓ-max ℓM ℓM') ℓN')
  isContraction = ∃[ K ∈ ℚ₊ ] isContractionWith K

  isContraction→isLipschitz : isContraction → isLipschitz M f N
  isContraction→isLipschitz = PT.map (map-snd snd)

  isContraction→isSeqContinuous : isContraction → isSeqContinuous M f N
  isContraction→isSeqContinuous =
    isLipschitz→isSeqContinuous _ _ _ ∘ isContraction→isLipschitz

Contraction[_,_] : PremetricSpace ℓM ℓM' → PremetricSpace ℓN ℓN' → Type _
Contraction[ M , N ] =
  Σ[ f ∈ (⟨ M ⟩ → ⟨ N ⟩) ] isContraction (snd M) f (snd N)

private
  module _ (R : CommRing ℓ-zero) where
    open CommRingStr (snd R)

    geo∑< : ∀ ε K [1-K]⁻¹ → ε · [1-K]⁻¹ · (1r - K) + K · (ε · [1-K]⁻¹) ≡ ε · [1-K]⁻¹
    geo∑< _ _ _ = solve! R

module _ (M : PremetricSpace ℓM ℓM') where

  open PremetricStr (snd M)
  open PremetricTheory M
  open PremetricReasoning
  open IsLipschitzWith
  open IsSeqContinuousAt

  isMetric : Type (ℓ-max ℓM ℓM')
  isMetric = ∀ (x y : ⟨ M ⟩) → ∃[ ε ∈ ℚ₊ ] (x ≈[ ε ] y)

  isPropIsMetric : isProp isMetric
  isPropIsMetric = isPropΠ2 λ _ _ → squash₁

  iterIsLipschitzWith^ : ∀ f L n
                       → IsLipschitzWith (snd M) f (snd M) L
                       → IsLipschitzWith (snd M) (iter n f) (snd M) (L ₊^ n)
  iterIsLipschitzWith^ f L zero    is-lip .pres≈ x y ε = subst≈ x y (sym (ℚ.·IdL _))
  iterIsLipschitzWith^ f L (suc n) is-lip .pres≈ x y ε =
      subst≈ (iter (suc n) f x) (iter (suc n) f y) (ℚ.·Assoc ⟨ L ⟩₊ _ _)
    ∘ is-lip .pres≈ (iter n f x) (iter n f y) (L ₊^ n ·₊ ε)
    ∘ iterIsLipschitzWith^ f L n is-lip .pres≈ x y ε

  module IterContractionWith (f : ⟨ M ⟩ → ⟨ M ⟩) (K : ℚ₊)
    ((K<1 , K-Lip) : isContractionWith (snd M) f (snd M) K) where

    private
      1-K = [ 1₊ -₊ K ]⟨ K<1 ⟩

    iterSuc≈ : ∀ n x ε → x ≈[ ε ] f x → iter n f x ≈[ K ₊^ n ·₊ ε ] iter (suc n) f x
    iterSuc≈ n x =
      (subst≈R (sym (iterSuc n f x)) ∘_) ∘ iterIsLipschitzWith^ _ K n K-Lip .pres≈ x _

    id≈iter : ∀ n x ε → x ≈[ ε ] f x → x ≈[ ε ₊/₊ 1-K ] iter n f x
    id≈iter zero    x ε _  = isRefl≈ x _
    id≈iter (suc n) x ε ≈f =
      begin≈[ ε ₊/₊ 1-K ]⟨ ε+K·[ε/[1-K]]≡ε/[1-K] ⟩
      x              ≈[ ε ]⟨ ≈f ⟩
      f x            ≈[ K ·₊ (ε ₊/₊ 1-K) ]⟨ K-Lip .pres≈ _ _ _ (id≈iter n x ε ≈f) ⟩
      f (iter n f x) ≈∎
      where
        ε+K·[ε/[1-K]]≡ε/[1-K] : ⟨ ε +₊ K ·₊ (ε ₊/₊ 1-K) ⟩₊ ≡ ⟨ ε ₊/₊ 1-K ⟩₊
        ε+K·[ε/[1-K]]≡ε/[1-K] =
          sym (congL ℚ._+_ (/₊· ⟨ ε ⟩₊ 1-K)) ∙ geo∑< ℚCR ⟨ ε ⟩₊ ⟨ K ⟩₊ _

    iter+≈ : ∀ m n x ε
           → x ≈[ ε ] f x
           → iter m f x ≈[ K ₊^ m ·₊ (ε ₊/₊ 1-K) ] iter (m ℕ.+ n) f x
    iter+≈ m n x ε = subst≈R (sym (iter+ m n f x))
      ∘ iterIsLipschitzWith^ _ K m K-Lip .pres≈ x (iter n f x) (ε ₊/₊ 1-K)
      ∘ id≈iter n x ε

  module BanachFixedPoint
    (inhabited : ∥ ⟨ M ⟩ ∥₁)
    (is-metric : isMetric)
    ((f , f-c) : Contraction[ M , M ])
    (completeM : isComplete)
    where

    private
      fˢ = isContraction→isSeqContinuous (snd M) _ (snd M) f-c

    fLimΣ : (s : ℕ → ⟨ M ⟩) → limitSeq s → limitSeq (f ∘ s)
    fLimΣ s l .fst = f  (fst l)
    fLimΣ s l .snd = fˢ (fst l) .presLim s (snd l)

    limΣ : (s : ℕ → ⟨ M ⟩) → isCauchySeqΣ s → limitSeq s
    limΣ s scs = isComplete→isSeqΣComplete completeM s scs

    lim : (s : ℕ → ⟨ M ⟩) → isCauchySeqΣ s → ⟨ M ⟩
    lim s scs = fst (limΣ s scs)

    isLimitLim : (s : ℕ → ⟨ M ⟩) → (scs : isCauchySeqΣ s) → isLimitSeq s (lim s scs)
    isLimitLim s scs = snd (limΣ s scs)

    limitSeq≡ : ∀ s {l} {l'} (l-lim : isLimitSeq s l) (l'-lim : isLimitSeq s l') → l ≡ l'
    limitSeq≡ s l-lim l'-lim = cong fst (isPropLimitSeq s (_ , l-lim) (_ , l'-lim))

    lim≡ : ∀ s scs l → isLimitSeq s l → lim s scs ≡ l
    lim≡ s scs = (cong fst ∘_) ∘ curry (isPropLimitSeq s (_ , isLimitLim s scs))

    lim∘suc⟶lim : ∀ s scs → isLimitSeq (s ∘ suc) (lim s scs)
    lim∘suc⟶lim s scs ε = do
      (N , N≤→≈ε) ← isLimitLim s scs ε
      return
        ( ℕ.predℕ N
        , λ n → N≤→≈ε (suc n) ∘ ℕ.≤-trans ≤-sucPredℕ ∘ ℕ.suc-≤-suc )

    open FixedPoint

    isUniqueFixedPoint : isProp (Σ[ u ∈ ⟨ M ⟩ ] f u ≡ u)
    isUniqueFixedPoint (u , fu≡u) (v , fv≡v) =
      ΣPathPProp (λ w → is-set (f w) w) $
      isSeparated≈ u v λ ε → proof (u ≈[ ε ] v , isProp≈ u v ε) by do
        (K , K<1 , K-lip) ← f-c
        (δ , u≈[δ]v) ← is-metric u v
        let
          (N , Kᴺ<ε/δ) = Limₙ⟶∞[_ⁿ].<1→Σℕ^< K K<1 (ε ₊/₊ δ)
          kᴺ-lip = iterIsLipschitzWith^ f K N K-lip .pres≈
          fᴺu≡u  = isFixed→isFixedIter _ f u N fu≡u
          fᴺv≡v  = isFixed→isFixedIter _ f v N fv≡v
        return (
          isMonotone≈< (</₊→·R< ⟨ K ₊^ N ⟩₊ _ δ Kᴺ<ε/δ)
            (subst2 _≈[ (K ₊^ N) ·₊ δ ]_ fᴺu≡u fᴺv≡v (kᴺ-lip u v δ u≈[δ]v)))

    ΣFixedPoint : Σ[ u ∈ ⟨ M ⟩ ] f u ≡ u
    ΣFixedPoint = proof (Σ[ u ∈ ⟨ M ⟩ ] f u ≡ u) , isUniqueFixedPoint by do
      u₀ ← inhabited
      (δ , u₀≈[δ]u₁) ← is-metric u₀ (f u₀)
      (K , K<1 , K-lip) ← f-c
      let
        open IterContractionWith f K (K<1 , K-lip)
        1-K = [ 1₊ -₊ K ]⟨ K<1 ⟩

        u : ℕ → ⟨ M ⟩
        u n = iter n f u₀

        ucs : isCauchySeqΣ u
        ucs = isCauchySeqΣ<→isCauchySeqΣ u $ λ ε →
          let
            (N , Kᴺ<ε/δ/1-K) = Limₙ⟶∞[_ⁿ].<1→Σℕ^< K K<1 (ε ₊/₊ (δ ₊/₊ 1-K))

            K^<Kᴺ : ∀ m → N ℕ.≤ m → K ₊^ m ≤₊ K ₊^ N
            K^<Kᴺ _ = ∈[0,1]→^AntimonoL≤ _ (0≤₊ K) (ℚ.<Weaken≤ _ _ K<1)

            Kᵐδ/1-K<ε : ∀ m → N ℕ.≤ m → K ₊^ m ·₊ (δ ₊/₊ 1-K) <₊ ε
            Kᵐδ/1-K<ε m N≤m = begin<
              ⟨ K ₊^ m ·₊ (δ ₊/₊ 1-K) ⟩₊ ≤⟨ K^<Kᴺ m N≤m ≤·[ _ , 0≤₊ (δ ₊/₊ 1-K) ] ⟩
              ⟨ K ₊^ N ·₊ (δ ₊/₊ 1-K) ⟩₊ <⟨ </₊→·R< _ ⟨ ε ⟩₊ (δ ₊/₊ 1-K) Kᴺ<ε/δ/1-K ⟩
              ⟨ ε ⟩₊                     ◾
          in
            ( N
            , λ m n N≤m (r , 1+r+m≡n) →
              subst≈R (cong u (ℕ.+-suc m r ∙∙ ℕ.+-comm (suc m) _ ∙∙ 1+r+m≡n))
              (isMonotone≈< (Kᵐδ/1-K<ε m N≤m) (iter+≈ m (suc r) u₀ δ u₀≈[δ]u₁)))

      return
        ( lim u ucs
        , limitSeq≡ _ (fLimΣ u (limΣ u ucs) .snd) (lim∘suc⟶lim u ucs))

    ∃!FixedPoint : isContr (Σ[ u ∈ ⟨ M ⟩ ] f u ≡ u)
    ∃!FixedPoint .fst = ΣFixedPoint
    ∃!FixedPoint .snd = isUniqueFixedPoint _
