{-# OPTIONS -WnoUnsupportedIndexedMatch #-}
module HoTTReals.Relation.Premetric.Instances.Functionv2 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Structure
open import Cubical.Relation.Premetric
open import Cubical.Relation.Premetric.Instances.Function
open import Cubical.Relation.Premetric.Mappings

open import Cubical.Data.Fin
open import Cubical.Data.Nat
import Cubical.Data.Rationals as ℚ
open import Cubical.Data.Rationals.Positive
open import Cubical.Data.Sigma
open import Cubical.Data.Vec as Vec
open import Cubical.Data.Vec.DepVec
open import Cubical.Data.Vec.NAry

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.PropositionalTruncation.Monad

open PremetricStr
open PremetricTheory

-- nAry function space

pattern fzero' = (0 , tt)
pattern fone'  = (1 , tt)
-- pattern fsuc' k =  (suc (k .fst) , k .snd) -- (suc (fst k) , snd k)

private
  variable
    ℓM ℓM' ℓN ℓN' : Level
    n : ℕ

  ℓnAry : Level → Level → Level → Level → ℕ → Level
  ℓnAry ℓM ℓM' ℓN ℓN' n = nAryLevel (ℓ-max (ℓ-max ℓM ℓM') (nAryLevel ℓM ℓN' n)) ℓN n

Multi_→PrSp_ : depVec (λ _ → Type ℓM) n → PremetricSpace ℓN ℓN'
             → PremetricSpace (nAryLevel ℓM ℓN n) (nAryLevel ℓM ℓN' n)
Multi_→PrSp_ {n = zero}  ⋆        N = N
Multi_→PrSp_ {n = suc n} (A □ As) N = A →PrSp (Multi As →PrSp N)

Multi[_]→PrSp_ : Vec (Type ℓM) n → PremetricSpace ℓN ℓN'
               → PremetricSpace (nAryLevel ℓM ℓN n) (nAryLevel ℓM ℓN' n)
Multi[ []     ]→PrSp N = N
Multi[ A ∷ As ]→PrSp N = A →PrSp (Multi[ As ]→PrSp N)

MultiIsometry[_,_]PrSpace : Vec (PremetricSpace ℓM ℓM') n → PremetricSpace ℓN ℓN'
                          → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
MultiIsometry[ []     , N ]PrSpace = N
MultiIsometry[ M ∷ Ms , N ]PrSpace =
  Isometry[ M , MultiIsometry[ Ms , N ]PrSpace ]PrSpace

MultiNE[_,_]PrSpace : Vec (PremetricSpace ℓM ℓM') n → PremetricSpace ℓN ℓN'
                    → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
MultiNE[ []     , N ]PrSpace = N
MultiNE[ M ∷ Ms , N ]PrSpace = NE[ M , MultiNE[ Ms , N ]PrSpace ]PrSpace

MultiL[_,_]PrSpace : Vec (PremetricSpace ℓM ℓM') n → PremetricSpace ℓN ℓN'
                   → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
MultiL[ []     , N ]PrSpace = N
MultiL[ M ∷ Ms , N ]PrSpace = L[ M , MultiL[ Ms , N ]PrSpace ]PrSpace

MultiUC[_,_]PrSpace : Vec (PremetricSpace ℓM ℓM') n → PremetricSpace ℓN ℓN'
                    → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
MultiUC[ []     , N ]PrSpace = N
MultiUC[ M ∷ Ms , N ]PrSpace = UC[ M , MultiUC[ Ms , N ]PrSpace ]PrSpace

MultiC[_,_]PrSpace : Vec (PremetricSpace ℓM ℓM') n → PremetricSpace ℓN ℓN'
                   → PremetricSpace (ℓnAry ℓM ℓM' ℓN ℓN' n) (nAryLevel ℓM ℓN' n)
MultiC[ []     , N ]PrSpace = N
MultiC[ M ∷ Ms , N ]PrSpace = C[ M , MultiC[ Ms , N ]PrSpace ]PrSpace

module _ (M : Vec (PremetricSpace ℓM ℓM') n) (N : PremetricSpace ℓN ℓN') where

  MultiNE[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  MultiNE[_,_] = ⟨ MultiNE[ M , N ]PrSpace ⟩

  MultiL[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  MultiL[_,_] = ⟨ MultiL[ M , N ]PrSpace ⟩

  MultiUC[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  MultiUC[_,_] = ⟨ MultiUC[ M , N ]PrSpace ⟩

  MultiC[_,_] : Type (ℓnAry ℓM ℓM' ℓN ℓN' n)
  MultiC[_,_] = ⟨ MultiC[ M , N ]PrSpace ⟩

isCompleteNAryNE : (M : Vec (PremetricSpace ℓM ℓM') n) → (N : PremetricSpace ℓN ℓN')
                 → isComplete N → isComplete MultiNE[ M , N ]PrSpace
isCompleteNAryNE []       N N-com = N-com
isCompleteNAryNE (M ∷ Ms) N N-com = isCompleteNE M _ (isCompleteNAryNE Ms N N-com)

private
  ∀⃗isNE : (M : Vec (PremetricSpace ℓM ℓM') (suc (suc n))) → (N : PremetricSpace ℓN ℓN')
         → ⟨ Multi[ Vec.map ⟨_⟩ M ]→PrSp N ⟩ → Type (ℓ-max (ℓ-max ℓM ℓM') ℓN')
  ∀⃗isNE (A ∷ B ∷ [])     N f = (a : ⟨ A ⟩) → IsNonExpansive (snd B) (f a) (snd N)
  ∀⃗isNE (A ∷ B ∷ C ∷ Ds) N f = (a : ⟨ A ⟩) → ∀⃗isNE (B ∷ C ∷ Ds) N (f a)

  onVarIsNE : (M : Vec (PremetricSpace ℓM ℓM') n) → (N : PremetricSpace ℓN ℓN')
            → Fin n → ⟨ Multi[ Vec.map ⟨_⟩ M ]→PrSp N ⟩ → Type (ℓ-max (ℓ-max ℓM ℓM') ℓN')
  onVarIsNE (A ∷ [])     N fzero'      f = IsNonExpansive (snd A) f (snd N)
  onVarIsNE (A ∷ B ∷ Cs) N fzero'      f = ∀ b → onVarIsNE (A ∷ Cs) N 0 (flip f b)
  onVarIsNE (A ∷ Bs)     N (suc k , p) f = ∀ a → onVarIsNE Bs N (k , p) (f a)

  onVarSucIsNE : (A : PremetricSpace ℓM ℓM')
               → (M : Vec (PremetricSpace ℓM ℓM') n) → (N : PremetricSpace ℓN ℓN')
               → (k : Fin n)
               → (f : ⟨ Multi[ Vec.map ⟨_⟩ (A ∷ M) ]→PrSp N ⟩)
               → onVarIsNE (A ∷ M) N (fsuc k) f
               → ∀ a → onVarIsNE M N k (f a)
  -- onVarSucIsNE A (B ∷ [])    N k f isNExₖ₊₁ = isNExₖ₊₁
  -- onVarSucIsNE A (B ∷ x ∷ M) N k f isNExₖ₊₁ = isNExₖ₊₁
  onVarSucIsNE A (B ∷ Cs) N k f isNExₖ₊₁ = isNExₖ₊₁

isMultiNE : (M : Vec (PremetricSpace ℓM ℓM') n) → (N : PremetricSpace ℓN ℓN')
          → ⟨ Multi[ Vec.map ⟨_⟩ M ]→PrSp N ⟩ → Type (ℓ-max (ℓ-max ℓM ℓM') ℓN')
isMultiNE {n = n} M N f = ∀ (k : Fin n) → onVarIsNE M N k f

isMultiNE→OnVarSucIsNE : (A : PremetricSpace ℓM ℓM')
                       → (M : Vec (PremetricSpace ℓM ℓM') n)
                       → (N : PremetricSpace ℓN ℓN')
                       → (f : ⟨ Multi[ Vec.map ⟨_⟩ (A ∷ M) ]→PrSp N ⟩)
                       → isMultiNE (A ∷ M) N f
                       → ∀ a → isMultiNE M N (f a)
isMultiNE→OnVarSucIsNE A (B ∷ Cs) N f isNE a k = isNE (fsuc k) a
-- onVarSucIsNE A Bs N k f (isNE (fsuc k)) a

isMultiNE$ : (A : PremetricSpace ℓM ℓM') → (M : Vec (PremetricSpace ℓM ℓM') n)
           → (N : PremetricSpace ℓN ℓN')
           → (f : ⟨ Multi[ Vec.map ⟨_⟩ (A ∷ M) ]→PrSp N ⟩)
           → isMultiNE (A ∷ M) N f
           → ∀ a → isMultiNE M N (f a)
isMultiNE$ A (B ∷ Cs) N f isNE = flip (isNE ∘ fsuc)

open IsNonExpansive

→MultiNE : (M : Vec (PremetricSpace ℓM ℓM') n) → (N : PremetricSpace ℓN ℓN')
         → (f : ⟨ Multi[ Vec.map ⟨_⟩ M ]→PrSp N ⟩) → isMultiNE M N f
         → MultiNE[ M , N ]
private
  →MultiNE≈ : (A : PremetricSpace ℓM ℓM') → (M : Vec (PremetricSpace ℓM ℓM') n)
            → (N : PremetricSpace ℓN ℓN')
            → (f : ⟨ Multi[ Vec.map ⟨_⟩ (A ∷ M) ]→PrSp N ⟩)
            → onVarIsNE (A ∷ M) N 0 f
            → ∀ x y
            → (fxNE : isMultiNE M N (f x))
            → (fyNE : isMultiNE M N (f y))
            → ∀ ε
            → _≈[_]_ (snd A) x ε y
            → _≈[_]_ (snd MultiNE[ M , N ]PrSpace)
              (→MultiNE M N (f x) fxNE) ε (→MultiNE M N (f y) fyNE)

→MultiNE []       N f _        = f
→MultiNE (A ∷ Bs) N f fNE .fst = →MultiNE (Bs) N (f _) ∘ isMultiNE$ A Bs N f fNE
→MultiNE (A ∷ Bs) N f fNE .snd .pres≈ x y =
  →MultiNE≈ A Bs N f (fNE 0) x y (isMultiNE$ A Bs N f fNE x) (isMultiNE$ A Bs N f fNE y)

→MultiNE≈ A []       N f fNE0 x y _ _ = pres≈ (fNE0) x y
→MultiNE≈ A (B ∷ Cs) N f fNE0 x y fxNE fyNE ε =
  _∘ isRounded≈ (snd A) x y ε $ PT.map $ map-snd $ map-snd
  λ x≈y b → →MultiNE≈ A Cs N (flip f b) (fNE0 b) x y
  (isMultiNE$ B Cs N (f x) fxNE b) (isMultiNE$ B Cs N (f y) fyNE b) _ x≈y

record MakeMultiNE (M : Vec (PremetricSpace ℓM ℓM') n) (N : PremetricSpace ℓN ℓN')
  : Type (ℓ-max (nAryLevel ℓM ℓN n) (ℓ-max (ℓ-max ℓM ℓM') ℓN')) where
  no-eta-equality
  field
    fun : ⟨ Multi[ Vec.map ⟨_⟩ M ]→PrSp N ⟩
    ne≈ : isMultiNE M N fun

  go : MultiNE[ M , N ]
  go = →MultiNE M N fun ne≈

module BinaryNE {A B : PremetricSpace ℓM ℓM'} {N : PremetricSpace ℓN ℓN'} where
  open FunctionSpace
  open FunctionSpace ⟨ B ⟩ N renaming (≈→→pointwise to ptw≈)
  open MakeMultiNE

  _$NE₂ : MultiNE[ A ∷ B ∷ [] , N ] → ⟨ A ⟩ → ⟨ B ⟩ → ⟨ N ⟩
  _$NE₂ = (fst ∘_) ∘ fst

  flipNE : MultiNE[ A ∷ B ∷ [] , N ] → MultiNE[ B ∷ A ∷ [] , N ]
  flipNE f = MakeMultiNE.go isNE where
    isNE : MakeMultiNE (B ∷ A ∷ []) N
    isNE .fun = flip (f $NE₂)
    isNE .ne≈ fzero' a        = snd (fst f a)
    isNE .ne≈ fone'  b .pres≈ = λ x y ε → flip (ptw≈ _ _ ε) b ∘ pres≈ (snd f) x y ε

  _[_,-]ⁿ : MultiNE[ A ∷ B ∷ [] , N ] → ⟨ A ⟩ → NE[ B , N ]
  _[_,-]ⁿ = fst

  _[-,_]ⁿ : MultiNE[ A ∷ B ∷ [] , N ] → ⟨ B ⟩ → NE[ A , N ]
  _[-,_]ⁿ = fst ∘ flipNE

module _ {M : PremetricSpace ℓM ℓM'} {N : PremetricSpace ℓN ℓN'} where
  open BinaryNE {A = M} {M} {N}
  open IsLipschitzWith
  open IsNonExpansive
  open PremetricReasoning N

  is2Lipschitz∘diagNE : (f : MultiNE[ M ∷ M ∷ [] , N ])
                      → IsLipschitzWith (snd M) (∘diag (f $NE₂)) (snd N) 2
  is2Lipschitz∘diagNE f .pres≈ x y ε x≈[ε]y =
    begin≈[ 2 ·₊ ε ]⟨ sym $ ℚ.·DistR+ 1 1 ⟨ ε ⟩₊ ∙ cong (∘diag ℚ._+_) (ℚ.·IdL ⟨ ε ⟩₊) ⟩
    (f $NE₂) x x ≈[ ε ]⟨ pres≈ (snd (f [ x ,-]ⁿ)) x y ε x≈[ε]y ⟩
    (f $NE₂) x y ≈[ ε ]⟨ pres≈ (snd (f [-, y ]ⁿ)) x y ε x≈[ε]y ⟩
    (f $NE₂) y y ≈∎

  ∘diagNEᴸ : MultiNE[ M ∷ M ∷ [] , N ] → L[ M , N ]
  fst (∘diagNEᴸ f) = ∘diag (f $NE₂)
  snd (∘diagNEᴸ f) = ∣ 2 , is2Lipschitz∘diagNE f ∣₁
