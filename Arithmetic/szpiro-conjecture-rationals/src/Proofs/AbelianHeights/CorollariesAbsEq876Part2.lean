module
public import Proofs.MatrixLinear.CorollariesNormExistsPred26

@[expose] public section

namespace Corollaries

open AbcStatement Real CongruenceSubgroup

private theorem abs_eq_lem_876 (W : WeierstrassCurve ℤ) :
    normDef (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [normDef, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem abelian_heights_lt_lem_82 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < normDef (W.map (Int.castRingHom ℂ)) := by
  rw [abs_eq_lem_876]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom]
  by_cases h4 : W.c₄ = 0
  · have core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0 := by
      intro core_arithmetic_eq_lem_23628
      apply hΔ
      have h := W.c_relation
      rw [h4, core_arithmetic_eq_lem_23628] at h
      norm_num at h
      exact h
    have h_ne_zero_hyp_922 : (W.c₆ : ℝ) ≠ 0 := by exact_mod_cast core_arithmetic_eq_lem_23628
    exact lt_max_of_lt_right (by positivity)
  · have h_eq_hyp_1048 : (W.c₄ : ℝ) ≠ 0 := by exact_mod_cast h4
    exact lt_max_of_lt_left (pow_pos     (abs_pos.mpr h_eq_hyp_1048) 3)

private theorem abelian_heights_le_of_norm_lem_4 (h_step_hyp_37434 : IsAbsNeZeroPred42) (hSP : IsNormNeZeroPred2)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} (hΔ : W.Δ ≠ 0)
    (hL : IsAbelianHeightsEqPred336 (W.map (Int.castRingHom ℂ)) L) {Ω : ℝ}
    (h_step_hyp_61992 : Ω = IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) :
    1 / 3 ≤ normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω := by
  have h_lt_hyp_2038 := abelian_heights_lt_lem_82 W hΔ
  set S := normDef (W.map (Int.castRingHom ℂ)) with hS
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos h_lt_hyp_2038 _
  have hneg : S ^ (-(1 / 12 : ℝ)) = (S ^ (1 / 12 : ℝ))⁻¹ := Real.rpow_neg h_lt_hyp_2038.le _
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹ ≤ Ω := by
    rcases h_step_hyp_61992 with rfl | ⟨ω, hω, h_step_hyp_2520, rfl⟩
    · have h_ne_zero_hyp_1774 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ]
        simpa using hΔ
      have h := h_step_hyp_37434 _ h_ne_zero_hyp_1774
      rwa [← abs_eq_lem_876 W, ← hS, hneg] at h
    · have h := hSP _ L hL ω hω h_step_hyp_2520
      rw [hneg] at h
      have hinv : 0 ≤ (S ^ (1 / 12 : ℝ))⁻¹ := inv_nonneg.mpr witt_subspace_prop_of_mvpoly_poly_lem_138.le
      linarith
  calc (1 / 3 : ℝ) = S ^ (1 / 12 : ℝ) * (1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel₀ witt_subspace_prop_of_mvpoly_poly_lem_138.ne', mul_one]
    _ ≤ S ^ (1 / 12 : ℝ) * Ω := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 witt_subspace_prop_of_mvpoly_poly_lem_138.le

theorem abelian_heights_eq_lem_2850 : IsMatrixLinearEqPred1824 := by
  intro h_mem_hyp_4378 hCoeff h_step_hyp_19830 h_step_hyp_37434 hSP r δ hδ
  obtain ⟨C, hC⟩ := h_step_hyp_19830 r δ hδ
  refine ⟨3 * max C 0, ?_⟩
  intro W L M f G θ h_mem_hyp_568 hG hadm Ω h_step_hyp_61992
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hf⟩ := h_mem_hyp_568
  have hE := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hbound := hC M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hadm
  have h_step_hyp_14954 := abelian_heights_le_of_norm_lem_4 h_step_hyp_37434 hSP hΔ hL h_step_hyp_61992
  have h_lt_hyp_1442 : 0 ≤ (M : ℝ) ^ (θ + δ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hK : 0 ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) h_lt_hyp_1442
  calc ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ) := hbound
    _ ≤ max C 0 * (M : ℝ) ^ (θ + δ) := mul_le_mul_of_nonneg_right (le_max_left C 0) h_lt_hyp_1442
    _ = 3 * max C 0 * (M : ℝ) ^ (θ + δ) * (1 / 3) := by ring
    _ ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) *
          (normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_left h_step_hyp_14954 hK
    _ = _ := by ring

end Corollaries
