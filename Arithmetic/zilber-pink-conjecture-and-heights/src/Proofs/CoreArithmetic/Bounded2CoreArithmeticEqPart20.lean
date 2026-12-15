import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6
import Proofs.CoreArithmetic.ConvexMeasureNs2026CoreArithmeticEqPart2

open Polynomial Matrix

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

open PlacedTensorLiouville.ConvexMeasureNs2026

private theorem core_arithmetic_eq_of_matrix_lem_468 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    matrixDef_736 g (e + 1) * matrixDef_328 α β e =
      matrixDef_328 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrixDef_736 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * matrixMatrixDef_274 g 0 + C β * matrixMatrixDef_274 g 1 := by
    simp only [matrixMatrixDef_274, map_add, map_mul]
    ring
  ext i j
  have hc : (matrixCoeffDef_6 (C α * matrixMatrixDef_274 g 0 + C β * matrixMatrixDef_274 g 1) e (e + 1) * matrixDef_736 g e) i j =
      (matrixCoeffDef_6 (C α * matrixMatrixDef_274 g 0 + C β * matrixMatrixDef_274 g 1) e (e + 1) *ᵥ
        MatrixLinearOneNs.coeff_eq_lem_6 e (matrixMatrixDef_274 g 0 ^ (j : ℕ) * matrixMatrixDef_274 g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [matrix_coeff_eq_lem_4 (α * g 0 0 + β * g 1 0), hl, hc,
    MatrixLinearOneNs.polynomial_rings_eq_of_deg_lem_8 _ (MatrixLinearOneNs.deg_lt_of_matrix_lem g j), core_arithmetic_eq_of_matrix_lem_266]
  simp only [matrixDef_736, MatrixLinearOneNs.coeff_eq_lem_6, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem core_arithmetic_eq_lem_21962 : MatrixCoprimeStruct := by
  intro R _ s Q h_le_hyp_532
  obtain ⟨u, v, huv⟩ := h_le_hyp_532
  refine ⟨fun e => matrixDef_736 !![v, s; -u, Q] e, fun e => matrixDef_736 !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← polynomial_rings_eq_of_matrix_lem_104, hg, matrix_det_coeff_ne_zero_lem]
  · rw [polynomial_rings_eq_of_matrix_lem_176]
    simp
  · rw [core_arithmetic_eq_of_matrix_lem_468]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
