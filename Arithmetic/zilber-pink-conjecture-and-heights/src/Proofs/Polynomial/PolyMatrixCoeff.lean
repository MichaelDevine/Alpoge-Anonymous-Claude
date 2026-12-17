import Proofs.NumberField.NumberFieldMatrixFinrank3
import Proofs.Measure.MeasurePolyMatrixEq22
import Proofs.MvPolynomial.MvpolyPolyMatrix161
import Proofs.Matrix.MatrixFinsetEq5

open Polynomial Matrix

namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

open aux_sym_4249.aux_sym_10033

private theorem of_matrix_lem_201 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    matrixDef_277 g (e + 1) * auxDef_4167 α β e =
      auxDef_4167 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrixDef_277 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * polyMatrixDef_9 g 0 + C β * polyMatrixDef_9 g 1 := by
    simp only [polyMatrixDef_9, map_add, map_mul]
    ring
  ext i j
  have hc : (polyMatrixCoeffDef_3 (C α * polyMatrixDef_9 g 0 + C β * polyMatrixDef_9 g 1) e (e + 1) * matrixDef_277 g e) i j =
      (polyMatrixCoeffDef_3 (C α * polyMatrixDef_9 g 0 + C β * polyMatrixDef_9 g 1) e (e + 1) *ᵥ
        AuxNs1672.aux_decl_138 e (polyMatrixDef_9 g 0 ^ (j : ℕ) * polyMatrixDef_9 g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [aux_sym_1805 (α * g 0 0 + β * g 1 0), hl, hc,
    AuxNs1672.eq_of_poly_lem_123 _ (AuxNs1672.lt_of_matrix_lem_2 g j), eq_of_matrix_lem_275]
  simp only [matrixDef_277, AuxNs1672.aux_decl_138, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem aux_lem_28375 : matrixDef_96 := by
  intro R _ s Q h_step_1917
  obtain ⟨u, v, huv⟩ := h_step_1917
  refine ⟨fun e => matrixDef_277 !![v, s; -u, Q] e, fun e => matrixDef_277 !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← eq_of_matrix_lem_552, hg, matrix_eq_lem_212]
  · rw [of_matrix_lem_360]
    simp
  · rw [of_matrix_lem_201]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
