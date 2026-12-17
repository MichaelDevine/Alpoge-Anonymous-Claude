module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660.AuxNs3507
open aux_sym_4157

def matrixDef_69 (P : Pair) (v : Fin P.n → P.K) : Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun l j => P.aux_sym_1508 j (v l) / v l

def derivationSumDef_12 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) : Derivation ℚ P.K P.K :=
  ∑ j, (matrixDef_69 P v)⁻¹ j i • P.aux_sym_1508 j

theorem sum_eq_lem_456 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) (w : P.K) :
    derivationSumDef_12 P v i w = ∑ j, (matrixDef_69 P v)⁻¹ j i * P.aux_sym_1508 j w := by
  rw [derivationSumDef_12, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp

theorem matrix_eq_lem_317 (P : Pair) (v : Fin P.n → P.K) (w : Fin P.n → P.K) :
    (Matrix.of fun l i => derivationSumDef_12 P v i (w l) / w l) = matrixDef_69 P w * (matrixDef_69 P v)⁻¹ := by
  ext l i
  simp only [Matrix.of_apply, Matrix.mul_apply, sum_eq_lem_456, matrixDef_69, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_det_eq_lem_70 (P : Pair) (v : Fin P.n → P.K) (aux_sym_6589 : P.aux_sym_10671 v ≠ 0)
    (w : Fin P.n → P.K) :
    P.aux_sym_10671 w = (Matrix.of fun l i => derivationSumDef_12 P v i (w l) / w l).det * P.aux_sym_10671 v := by
  have hu : IsUnit (matrixDef_69 P v).det := isUnit_iff_ne_zero.2 aux_sym_6589
  change (matrixDef_69 P w).det = _ * (matrixDef_69 P v).det
  rw [matrix_eq_lem_317, ← Matrix.det_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

theorem aux_eq_lem_11631 (P : Pair) (v : Fin P.n → P.K) (aux_sym_6589 : P.aux_sym_10671 v ≠ 0) (i : Fin P.n)
    (w : P.K) :
    P.aux_sym_10671 (Function.update v i w) = derivationSumDef_12 P v i w / w * P.aux_sym_10671 v := by
  have hu : IsUnit (matrixDef_69 P v).det := isUnit_iff_ne_zero.2 aux_sym_6589
  set c : Fin P.n → P.K := fun l => derivationSumDef_12 P v l w / w
  have hc : c = Matrix.vecMul (fun j => P.aux_sym_1508 j w / w) (matrixDef_69 P v)⁻¹ := by
    funext l
    simp only [c, Matrix.vecMul, dotProduct, sum_eq_lem_456, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have aux_sym_10077 : (fun j => P.aux_sym_1508 j w / w) = ∑ l, c l • matrixDef_69 P v l := by
    have h : ∑ l, c l • matrixDef_69 P v l = Matrix.vecMul c (matrixDef_69 P v) := by
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hM : matrixDef_69 P (Function.update v i w) =
      (matrixDef_69 P v).updateRow i (∑ l, c l • matrixDef_69 P v l) := by
    rw [← aux_sym_10077]
    ext l j
    by_cases hl : l = i
    · subst hl
      simp [matrixDef_69]
    · simp [matrixDef_69, hl]
  change (matrixDef_69 P (Function.update v i w)).det = _
  rw [hM, Matrix.det_updateRow_sum, smul_eq_mul]
  rfl

end aux_sym_5167.AuxNs2660.AuxNs3507
