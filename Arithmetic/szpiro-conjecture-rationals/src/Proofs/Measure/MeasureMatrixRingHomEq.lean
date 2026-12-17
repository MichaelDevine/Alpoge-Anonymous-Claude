module
public import Proofs.Measure.MeasureMatrixEnnreal

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem eq_of_complex_lem_58 {N p : ℕ} [NeZero p] (g : ℍ → ℂ)
    (hg : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) {δ : SL(2, ℤ)} (h_step_39298 : (p : ℤ) ∣ δ 0 1)
    (h_step_39059 : (N : ℤ) ∣ δ 1 0) :
    (g ∣[(2 : ℤ)] matrixDef_349 p) ∣[(2 : ℤ)] δ = g ∣[(2 : ℤ)] matrixDef_349 p := by
  obtain ⟨b, hb⟩ := h_step_39298
  obtain ⟨c, hc⟩ := h_step_39059
  have aux_sym_6395 := δ.det_coe
  rw [Matrix.det_fin_two, hb, hc] at aux_sym_6395
  obtain ⟨δ', h_step_44196, aux_sym_3145, h_step_42554, h_step_11541⟩ : ∃ δ' : SL(2, ℤ), δ' 0 0 = δ 0 0 ∧ δ' 0 1 = b ∧
      δ' 1 0 = p * N * c ∧ δ' 1 1 = δ 1 1 :=
    ⟨⟨!![δ 0 0, b; p * N * c, δ 1 1], by rw [Matrix.det_fin_two_of]; linear_combination aux_sym_6395⟩,
      rfl, rfl, rfl, rfl⟩
  have hmem : δ' ∈ Gamma0 (p * N) := by
    rw [Gamma0_mem, h_step_42554]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, by push_cast; ring⟩
  have h_step_47478 : matrixDef_349 p * (δ : GL (Fin 2) ℝ) = (δ' : GL (Fin 2) ℝ) * matrixDef_349 p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix_eq_lem_256, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, h_step_44196, aux_sym_3145, h_step_42554, h_step_11541,
        Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, h_step_47478, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hg δ' hmem]

end AuxNs3019
