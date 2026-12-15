module
public import Proofs.WittSubspace.CurveReductionInfPlaceFinPart2
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open MvPolynomial NumberField Module AbcStatement
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Bounded2)

def IsMvpolyPolyInfPlaceLePred4 (G : ℕ → ℕ) : Prop :=
  CoreArithmeticNs3170 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded2 s q) → IsPrimeCoeffMvpolyExistsPred (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), discrLogAbsDef_6 F ≤ J / G s →
        IsInfPlaceFinPlaceMvpolyEqZeroPred (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        infPlaceFinPlaceDef_2 (fun f => t (β f)) a b < J / s

end Arithmetic2.CurveReduction
