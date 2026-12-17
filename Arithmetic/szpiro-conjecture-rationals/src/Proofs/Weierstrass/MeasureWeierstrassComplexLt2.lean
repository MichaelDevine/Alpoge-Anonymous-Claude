module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem complex_lt_of_weierstrass_lem_3 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < auxDef_564 (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have aux_sym_10106 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have aux_sym_10046 : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have aux_sym_6327 : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm aux_sym_10106 (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [aux_sym_10046, aux_sym_6327, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem log_le_lem_788 (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_step_50112 : (0 : ℝ) ≤ 2 * M := by positivity
  have h_step_46413 : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div h_step_50112 (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ h_step_46413 hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast h_step_50112]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem le_of_weierstrass_complex_lem (hA : weierstrassComplexDef_28) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : weierstrassComplexDef_10 W L) (hS : 0 < auxDef_564 W) :
    0 < complexDef_387 L ∧ (complexDef_387 L)⁻¹ ≤ 2 * auxDef_564 W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  rw [rpow_neg hS.le] at h
  have aux_sym_8976 : 0 < (1 / 2) * (auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_step_1965 : 0 < complexDef_387 L := aux_sym_8976.trans_le h
  refine ⟨h_step_1965, ?_⟩
  rw [inv_le_comm₀ h_step_1965 (by positivity)]
  calc (2 * auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ complexDef_387 L := h

theorem aux_lem_31233 : auxDef_8641 := by
  intro h_step_56114 hCoeff h_step_37329 h_step_28045 h_step_13558 h_step_28906 δ hδ
  obtain ⟨aux_sym_1951, aux_sym_10051⟩ := h_step_37329
  obtain ⟨aux_sym_7783, h_step_12434⟩ := h_step_13558 (δ / 2) (by positivity)
  refine ⟨4 * π ^ 2 * (aux_sym_1951 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max aux_sym_7783 0 * 2, ?_⟩
  intro W L M f ⟨hΔ, aux_sym_2099, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : weierstrassPrimeDef_23 W a := h_step_56114 W hΔ aux_sym_2099
  obtain ⟨c, hc1, hcle, hper⟩ := aux_sym_10051 W L M f a hΔ hL hM ha hf
  have aux_sym_4153 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_step_19628⟩ := h_step_28045 M f a c L hM hc1 aux_sym_4153 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  have hS := complex_lt_of_weierstrass_lem_3 W hΔ
  obtain ⟨h_step_1965, hinv⟩ := le_of_weierstrass_complex_lem h_step_28906 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_step_52482 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have aux_sym_514 : (c : ℝ) ^ 2 ≤ aux_sym_1951 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2)) := by
    calc (c : ℝ) ^ 2 ≤ (aux_sym_1951 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = aux_sym_1951 ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_lem_788 δ hδ M hM) (sq_nonneg _)
  have hP : integralComplexNormDef_2 f ≤ max aux_sym_7783 0 * (M : ℝ) ^ (1 + δ / 2) :=
    (h_step_12434 M f a hM hf (hCoeff W a ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hP0 : 0 ≤ integralComplexNormDef_2 f := by
    unfold integralComplexNormDef_2
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_step_35136 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add h_step_52482]; ring_nf
  have h_step_51859 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f * (complexDef_387 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_step_1965]
    exact h_step_19628
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f * (complexDef_387 L)⁻¹ := h_step_51859
    _ ≤ 4 * π ^ 2 * (aux_sym_1951 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2))) *
          (max aux_sym_7783 0 * (M : ℝ) ^ (1 + δ / 2)) *
          (2 * auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 4 * π ^ 2 * (aux_sym_1951 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max aux_sym_7783 0 * 2 *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) *
          auxDef_564 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) := by ring
    _ = _ := by rw [h_step_35136]

end AuxNs3019
