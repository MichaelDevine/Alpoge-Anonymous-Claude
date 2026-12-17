module
public import Proofs.Weierstrass.MeasureWeierstrassComplex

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

private theorem log_le_lem_404 (n M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hδ1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).mpr hn1
  have h2 : (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have h_step_17156 : 16 / (1 / ((n : ℝ) + 1)) ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  calc log (2 * M) ^ 2
      ≤ 16 / (1 / ((n : ℝ) + 1)) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := log_le_lem_788 _ hδ M hM
    _ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by rw [h_step_17156]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by ring

private theorem le_of_weierstrass_complex_lem (hA : weierstrassComplexDef_28) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : weierstrassComplexDef_10 W L) (hS : 0 < auxDef_564 W) :
    0 < complexDef_387 L ∧ (complexDef_387 L)⁻¹ ≤ 2 * auxDef_564 W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  have hpos : 0 < auxDef_564 W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have aux_sym_8976 : 0 < (1 / 2) * (auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_step_1965 : 0 < complexDef_387 L := aux_sym_8976.trans_le h
  refine ⟨h_step_1965, ?_⟩
  rw [inv_le_comm₀ h_step_1965 (by positivity)]
  calc (2 * auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ complexDef_387 L := h

theorem aux_lem_12511 : auxDef_12129 := by
  intro c P h_step_56114 hCoeff h_step_37329 h_step_28045 h_step_13558 h_step_28906 n W L M f ⟨hΔ, aux_sym_2099, hL, hM, hf⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_step_52427
  set a := (W.baseChange ℚ).LFunction
  have ha : weierstrassPrimeDef_23 W a := h_step_56114 W hΔ aux_sym_2099
  obtain ⟨c', hc1, hcle, hper⟩ := h_step_37329 W L M f a hΔ hL hM ha hf
  have aux_sym_4153 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_step_19628⟩ := h_step_28045 M f a c' L hM hc1 aux_sym_4153 hf hper
  refine ⟨c', D, hc1, hper, hD, ?_⟩
  set S := auxDef_564 (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := complex_lt_of_weierstrass_lem_3 W hΔ
  obtain ⟨h_step_1965, hinv⟩ := le_of_weierstrass_complex_lem h_step_28906 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_step_52482 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c' := by positivity
  have aux_sym_514 : (c' : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    calc (c' : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_lem_404 n M hM) (sq_nonneg _)
  have aux_sym_4200 : (1 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 + δ / 2 := by
    rw [h_step_52427]
    push_cast
    field_simp
    ring
  have hP : integralComplexNormDef_2 f ≤ (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2) := by
    have h := h_step_13558 (2 * n + 1) M f a hM hf (hCoeff W a ha)
    rwa [aux_sym_4200] at h
  have hP0 : 0 ≤ integralComplexNormDef_2 f := by
    unfold integralComplexNormDef_2
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_step_35136 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add h_step_52482]; ring_nf
  have h_step_51859 : (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * integralComplexNormDef_2 f * (complexDef_387 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_step_1965]
    exact h_step_19628
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ) *
      S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * integralComplexNormDef_2 f * (complexDef_387 L)⁻¹ := h_step_51859
    _ ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2)) * (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) * S ^ (1 / 6 : ℝ)) := by ring
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) := by rw [h_step_35136]
    _ ≤ 2560 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by
      unfold auxDef_12320
      push_cast
      ring

end AuxNs3019
