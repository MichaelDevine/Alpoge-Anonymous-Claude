module

public import Proofs.Measure.MeasurePolyMatrixLe10

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs153

open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_10020

theorem nnreal_eq_zero_of_matrix_det_lem {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (hM : M.aux_sym_127 = 1) {k' : ℕ} (D' : aux_sym_10033.AuxStruct29 M k')
    (hk' : 2 ≤ k') {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D'.aux_sym_10349 (aux_sym_1536 g)) :
    √(aux_sym_2804 (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) ^ 2 + D'.aux_sym_228.auxDef_7978 D'.aux_sym_228 / (k' : ℝ) ^ 2 -
        2 * D'.aux_sym_228.aux_sym_281 g (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) / (k' : ℝ)) = 0 := by
  have aux_sym_6142 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hp : aux_sym_1536 g ≠ 0 := by
    intro h
    apply hg
    simp only [aux_sym_1536, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have h1 := aux_sym_10033.aux_le_lem_2016 D' hk' hg hoff (k' : NNReal) (by simp) (by positivity) D'.aux_sym_228
  have h3 : D'.aux_sym_228.auxDef_7978 D'.aux_sym_228 = aux_sym_2804 (D'.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) ^ 2 := AuxStruct209.aux_eq_lem_7502 D'.aux_sym_228 hp
  have h2 : aux_sym_2804 (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) =
      (k' : ℝ)⁻¹ * aux_sym_2804 (D'.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) := by
    rw [aux_eq_lem_14871]
    simp
  rw [Real.sqrt_eq_zero']
  rw [h2]
  rw [h3] at h1 ⊢
  simp only [NNReal.coe_natCast] at h1
  set N := aux_sym_2804 (D'.aux_sym_228.aux_sym_347 (aux_sym_1536 g))
  set C := D'.aux_sym_228.aux_sym_281 g (((k' : NNReal))⁻¹ • D'.aux_sym_228.aux_sym_347 (aux_sym_1536 g))
  have h4 : N ^ 2 / (k' : ℝ) ^ 2 ≤ C / k' := by
    rw [show N ^ 2 / (k' : ℝ) ^ 2 = N ^ 2 / k' / k' by ring]
    exact div_le_div_of_nonneg_right h1 aux_sym_6142.le
  have h5 : ((k' : ℝ)⁻¹ * N) ^ 2 = N ^ 2 / (k' : ℝ) ^ 2 := by
    field_simp
  rw [h5]
  have : 2 * C / k' = 2 * (C / k') := by ring
  rw [this]
  linarith

end aux_sym_10207.aux_sym_4778.AuxNs153
