module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs572

def IsMvpolyPolyIdealNeZeroPred10 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < g → 0 < M →
  SchemesCurvesNs270 τ → (∀ z, matrixDef_362 M τ z ≠ 0) → DenseRange (convex_measure_exists_lem_240 τ) →
  (∀ c, Differentiable ℂ fun z => matrixDef_362 M τ z c) →
  mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M ≤
    Ideal.map (MvPolynomial.map (algebraMap ArtinGaloisStruct462 ℂ)) (mvpolyPolyIdealDef_176 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 ℂ) τ M)

end Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs572
