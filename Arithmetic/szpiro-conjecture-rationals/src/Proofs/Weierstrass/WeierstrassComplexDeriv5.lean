module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real CongruenceSubgroup

private theorem complex_of_weierstrass_lem (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem complex_lt_of_weierstrass_lem_4 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < auxDef_564 (W.map (Int.castRingHom ℂ)) := by
  rw [complex_of_weierstrass_lem]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom]
  by_cases h4 : W.c₄ = 0
  · have aux_sym_10106 : W.c₆ ≠ 0 := by
      intro aux_sym_10106
      apply hΔ
      have h := W.c_relation
      rw [h4, aux_sym_10106] at h
      norm_num at h
      exact h
    have h_step_25839 : (W.c₆ : ℝ) ≠ 0 := by exact_mod_cast aux_sym_10106
    exact lt_max_of_lt_right (by positivity)
  · have h_step_6129 : (W.c₄ : ℝ) ≠ 0 := by exact_mod_cast h4
    exact lt_max_of_lt_left (pow_pos     (abs_pos.mpr h_step_6129) 3)

private theorem complex_le_of_weierstrass_norm_lem (h_step_33053 : weierstrassDef_37) (hSP : weierstrassComplexNormDef_2)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} (hΔ : W.Δ ≠ 0)
    (hL : weierstrassComplexDef_10 (W.map (Int.castRingHom ℂ)) L) {Ω : ℝ}
    (h_step_54887 : Ω = integralWeierstrassDef (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) :
    1 / 3 ≤ auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω := by
  have h_step_49122 := complex_lt_of_weierstrass_lem_4 W hΔ
  set S := auxDef_564 (W.map (Int.castRingHom ℂ)) with hS
  have aux_sym_5102 : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos h_step_49122 _
  have hneg : S ^ (-(1 / 12 : ℝ)) = (S ^ (1 / 12 : ℝ))⁻¹ := Real.rpow_neg h_step_49122.le _
  have aux_sym_8976 : 1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹ ≤ Ω := by
    rcases h_step_54887 with rfl | ⟨ω, hω, h_step_2164, rfl⟩
    · have h_step_47674 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ]
        simpa using hΔ
      have h := h_step_33053 _ h_step_47674
      rwa [← complex_of_weierstrass_lem W, ← hS, hneg] at h
    · have h := hSP _ L hL ω hω h_step_2164
      rw [hneg] at h
      have hinv : 0 ≤ (S ^ (1 / 12 : ℝ))⁻¹ := inv_nonneg.mpr aux_sym_5102.le
      linarith
  calc (1 / 3 : ℝ) = S ^ (1 / 12 : ℝ) * (1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel₀ aux_sym_5102.ne', mul_one]
    _ ≤ S ^ (1 / 12 : ℝ) * Ω := mul_le_mul_of_nonneg_left aux_sym_8976 aux_sym_5102.le

theorem aux_lem_29420 : auxDef_12888 := by
  intro h_step_56114 hCoeff h_step_17552 h_step_33053 hSP r δ hδ
  obtain ⟨C, hC⟩ := h_step_17552 r δ hδ
  refine ⟨3 * max C 0, ?_⟩
  intro W L M f G θ h_step_6957 hG hadm Ω h_step_54887
  obtain ⟨hΔ, aux_sym_2099, hL, hM, hf⟩ := h_step_6957
  have hE := h_step_56114 W hΔ aux_sym_2099
  have hbound := hC M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hadm
  have h_step_13197 := complex_le_of_weierstrass_norm_lem h_step_33053 hSP hΔ hL h_step_54887
  have h_step_35136 : 0 ≤ (M : ℝ) ^ (θ + δ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hK : 0 ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) h_step_35136
  calc ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ) := hbound
    _ ≤ max C 0 * (M : ℝ) ^ (θ + δ) := mul_le_mul_of_nonneg_right (le_max_left C 0) h_step_35136
    _ = 3 * max C 0 * (M : ℝ) ^ (θ + δ) * (1 / 3) := by ring
    _ ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) *
          (auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_left h_step_13197 hK
    _ = _ := by ring

end AuxNs3019
