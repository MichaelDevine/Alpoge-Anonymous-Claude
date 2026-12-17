module
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly7
public import Proofs.General.AuxLemmas1285

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem complex_lt_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem le_of_weierstrass_complex_lem_2 (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : weierstrassComplexDef_10 W L) (hS : 0 < auxDef_564 W) :
    0 < complexDef_387 L ∧ (complexDef_387 L)⁻¹ ≤ 2 * auxDef_564 W ^ (1 / 6 : ℝ) := by
  have h := aux_lem_30625 W L hL
  have hpos : 0 < auxDef_564 W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have aux_sym_8976 : 0 < (1 / 2) * (auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_step_1965 : 0 < complexDef_387 L := aux_sym_8976.trans_le h
  refine ⟨h_step_1965, ?_⟩
  rw [inv_le_comm₀ h_step_1965 (by positivity)]
  calc (2 * auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (auxDef_564 W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ complexDef_387 L := h

private theorem log_le_lem_421 (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ≤ 1 + log M := by
  have aux_sym_7333 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [log_mul (by norm_num) aux_sym_7333.ne']
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem aux_lem_2272 (h_step_37329 : weierstrassComplexLogDef_4) (h_step_13558 : logDef_14) : weierstrassComplexLogDef := by
  intro W L M f ⟨hΔ, aux_sym_2099, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : weierstrassPrimeDef_23 W a := aux_lem_31646 W hΔ aux_sym_2099
  obtain ⟨c, hc1, hcle, hper⟩ := h_step_37329 W L M f a hΔ hL hM ha hf
  have aux_sym_4153 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_step_19628⟩ := aux_lem_12677 M f a c L hM hc1 aux_sym_4153 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  set S := auxDef_564 (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := complex_lt_of_weierstrass_lem_2 W hΔ
  obtain ⟨h_step_1965, hinv⟩ := le_of_weierstrass_complex_lem_2 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_step_14570 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have aux_sym_514 : (c : ℝ) ^ 2 ≤ 200000 ^ 2 * (1 + log M) ^ 2 := by
    calc (c : ℝ) ^ 2 ≤ (200000 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ ≤ (200000 * (1 + log M)) ^ 2 := by
        have h_step_11388 : 0 ≤ log (2 * (M : ℝ)) := log_nonneg (by linarith)
        gcongr
        exact log_le_lem_421 M hM
      _ = 200000 ^ 2 * (1 + log M) ^ 2 := by ring
  have hP : integralComplexNormDef_2 f ≤ 10 * M * (1 + log M) ^ 4 :=
    h_step_13558 M f a hM hf (aux_lem_21956 W a ha)
  have hP0 : 0 ≤ integralComplexNormDef_2 f := by
    unfold integralComplexNormDef_2
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_step_51859 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f * (complexDef_387 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_step_1965]
    exact h_step_19628
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f * (complexDef_387 L)⁻¹ := h_step_51859
    _ ≤ 4 * π ^ 2 * (200000 ^ 2 * (1 + log M) ^ 2) * (10 * M * (1 + log M) ^ 4) *
          (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 8 * π ^ 2 * 400000000000 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    _ = 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by ring

end AuxNs3019
