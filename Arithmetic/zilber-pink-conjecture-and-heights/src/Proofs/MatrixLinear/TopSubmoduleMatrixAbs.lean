import Proofs.ArtinGalois.TopCoreArithmeticNs2402

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top
open Matrix Lie

def IsSubmoduleMatrixAbsExistsPred10 : Prop := ∀ m (L' : MatrixMatrixSumStruct m), ∀ J' ∈ matrix_linear_nonempty_lem_12 L', ∀ E' r A (P' : MatrixLinearNs946 L' J' E' (r := r) A ⊤) E, CombinatoricsGraphNs366 E' → CombinatoricsGraphNs366 E → E' ≤ E →
  ∃ (n : ℕ) (L : MatrixMatrixSumStruct n) (φ : Matrix (Fin n) (Fin m) ℤ), CoreArithmeticNs40 L L' φ ∧ matrixMatrixDef_34 φ *ᵥ J' ∈ matrix_linear_nonempty_lem_12 L ∧
    (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P : MatrixLinearNs946 L (matrixMatrixDef_34 φ *ᵥ J') E A ⊤, P.Full ∧ P.μ = P'.μ
theorem schemes_curves_eq_lem_1782 (h : IsSubmoduleMatrixAbsExistsPred10) : IsMatrixExistsPred210 := fun m L' J' a E' r A P' E b c d =>
  let ⟨n, L, φ, x, y, _, z⟩ := h m L' J' a E' r A P' E b c d
  ⟨n, L, φ, x, y, z⟩
end PureShimura.Top
