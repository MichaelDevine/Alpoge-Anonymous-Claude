module
public import Proofs.MatrixLinear.CorollariesMatrixDet92

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem matrix_linear_dvd_lem_4 {N p : ℕ} [NeZero p] (g : ℍ → ℂ)
    (hg : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) {δ : SL(2, ℤ)} (h_mem_hyp_3054 : (p : ℤ) ∣ δ 0 1)
    (h_step_hyp_44218 : (N : ℤ) ∣ δ 1 0) :
    (g ∣[(2 : ℤ)] matrixDetDef_92 p) ∣[(2 : ℤ)] δ = g ∣[(2 : ℤ)] matrixDetDef_92 p := by
  obtain ⟨b, hb⟩ := h_mem_hyp_3054
  obtain ⟨c, hc⟩ := h_step_hyp_44218
  have diff_det_eq_of_matrix_lem_6 := δ.det_coe
  rw [Matrix.det_fin_two, hb, hc] at diff_det_eq_of_matrix_lem_6
  obtain ⟨δ', h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094⟩ : ∃ δ' : SL(2, ℤ), δ' 0 0 = δ 0 0 ∧ δ' 0 1 = b ∧
      δ' 1 0 = p * N * c ∧ δ' 1 1 = δ 1 1 :=
    ⟨⟨!![δ 0 0, b; p * N * c, δ 1 1], by rw [Matrix.det_fin_two_of]; linear_combination diff_det_eq_of_matrix_lem_6⟩,
      rfl, rfl, rfl, rfl⟩
  have hmem : δ' ∈ Gamma0 (p * N) := by
    rw [Gamma0_mem, h_step_hyp_48100]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, by push_cast; ring⟩
  have h_eq_hyp_8270 : matrixDetDef_92 p * (δ : GL (Fin 2) ℝ) = (δ' : GL (Fin 2) ℝ) * matrixDetDef_92 p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix_eq_lem_2212, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094,
        Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, h_eq_hyp_8270, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hg δ' hmem]

end Corollaries
