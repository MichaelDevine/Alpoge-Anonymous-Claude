module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858.CoreArithmeticNs2054
open AbcStatement

def matrixDef_186 (P : Pair) (v : Fin P.n → P.K) : Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun l j => P.deriv_sum_eq_of_coeff_lem j (v l) / v l

def sumDef_398 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) : Derivation ℚ P.K P.K :=
  ∑ j, (matrixDef_186 P v)⁻¹ j i • P.deriv_sum_eq_of_coeff_lem j

theorem sum_eq_lem_1322 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) (w : P.K) :
    sumDef_398 P v i w = ∑ j, (matrixDef_186 P v)⁻¹ j i * P.deriv_sum_eq_of_coeff_lem j w := by
  rw [sumDef_398, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp

theorem matrix_eq_lem_2806 (P : Pair) (v : Fin P.n → P.K) (w : Fin P.n → P.K) :
    (Matrix.of fun l i => sumDef_398 P v i (w l) / w l) = matrixDef_186 P w * (matrixDef_186 P v)⁻¹ := by
  ext l i
  simp only [Matrix.of_apply, Matrix.mul_apply, sum_eq_lem_1322, matrixDef_186, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_det_eq_lem_196 (P : Pair) (v : Fin P.n → P.K) (core_arithmetic_eq_lem_15176 : P.matrixDetDef_90 v ≠ 0)
    (w : Fin P.n → P.K) :
    P.matrixDetDef_90 w = (Matrix.of fun l i => sumDef_398 P v i (w l) / w l).det * P.matrixDetDef_90 v := by
  have hu : IsUnit (matrixDef_186 P v).det := isUnit_iff_ne_zero.2 core_arithmetic_eq_lem_15176
  change (matrixDef_186 P w).det = _ * (matrixDef_186 P v).det
  rw [matrix_eq_lem_2806, ← Matrix.det_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

theorem matrix_linear_eq_lem_9852 (P : Pair) (v : Fin P.n → P.K) (core_arithmetic_eq_lem_15176 : P.matrixDetDef_90 v ≠ 0) (i : Fin P.n)
    (w : P.K) :
    P.matrixDetDef_90 (Function.update v i w) = sumDef_398 P v i w / w * P.matrixDetDef_90 v := by
  have hu : IsUnit (matrixDef_186 P v).det := isUnit_iff_ne_zero.2 core_arithmetic_eq_lem_15176
  set c : Fin P.n → P.K := fun l => sumDef_398 P v l w / w
  have hc : c = Matrix.vecMul (fun j => P.deriv_sum_eq_of_coeff_lem j w / w) (matrixDef_186 P v)⁻¹ := by
    funext l
    simp only [c, Matrix.vecMul, dotProduct, sum_eq_lem_1322, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have artin_galois_le_lem_3434 : (fun j => P.deriv_sum_eq_of_coeff_lem j w / w) = ∑ l, c l • matrixDef_186 P v l := by
    have h : ∑ l, c l • matrixDef_186 P v l = Matrix.vecMul c (matrixDef_186 P v) := by
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hM : matrixDef_186 P (Function.update v i w) =
      (matrixDef_186 P v).updateRow i (∑ l, c l • matrixDef_186 P v l) := by
    rw [← artin_galois_le_lem_3434]
    ext l j
    by_cases hl : l = i
    · subst hl
      simp [matrixDef_186]
    · simp [matrixDef_186, hl]
  change (matrixDef_186 P (Function.update v i w)).det = _
  rw [hM, Matrix.det_updateRow_sum, smul_eq_mul]
  rfl

end Arithmetic2.PolynomialRingsNs858.CoreArithmeticNs2054
