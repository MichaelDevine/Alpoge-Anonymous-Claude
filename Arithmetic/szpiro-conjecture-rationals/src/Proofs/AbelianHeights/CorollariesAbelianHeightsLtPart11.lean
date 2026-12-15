module
public import Proofs.AbelianHeights.CorollariesSizeRoot
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart109

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem abelian_heights_lt_lem_38 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < normDef (W.map (Int.castRingHom ℂ)) := by
  by_contra h
  have h4 : ‖(W.map (Int.castRingHom ℂ)).c₄‖ ^ 3 ≤ 0 :=
    (le_max_left _ _).trans (not_lt.mp h)
  have core_arithmetic_eq_lem_23628 : ‖(W.map (Int.castRingHom ℂ)).c₆‖ ^ 2 ≤ 0 :=
    (le_max_right _ _).trans (not_lt.mp h)
  have combinatoricsGraphDef_634 : (W.map (Int.castRingHom ℂ)).c₄ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      (le_antisymm h4 (by positivity)))
  have polynomial_rings_prop_lem_1164 : (W.map (Int.castRingHom ℂ)).c₆ = 0 :=
    norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm core_arithmetic_eq_lem_23628 (by positivity)))
  have hrel := (W.map (Int.castRingHom ℂ)).c_relation
  rw [combinatoricsGraphDef_634, polynomial_rings_prop_lem_1164, WeierstrassCurve.map_Δ] at hrel
  have : ((W.Δ : ℤ) : ℂ) = 0 := by
    have h1728 : (1728 : ℂ) ≠ 0 := by norm_num
    simpa [h1728] using hrel
  exact hΔ (by exact_mod_cast this)

private theorem abelian_heights_le_lem_572 (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : IsAbelianHeightsEqPred336 W L) (hS : 0 < normDef W) :
    0 < absDef_354 L ∧ (absDef_354 L)⁻¹ ≤ 2 * normDef W ^ (1 / 6 : ℝ) := by
  have h := core_arithmetic_eq_lem_23698 W L hL
  have hpos : 0 < normDef W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 < (1 / 2) * (normDef W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_step_hyp_2292 : 0 < absDef_354 L := polynomial_rings_le_of_mvpoly_poly_lem_152.trans_le h
  refine ⟨h_step_hyp_2292, ?_⟩
  rw [inv_le_comm₀ h_step_hyp_2292 (by positivity)]
  calc (2 * normDef W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (normDef W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ absDef_354 L := h

private theorem abelian_heights_le_lem_570 (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ≤ 1 + log M := by
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [log_mul (by norm_num) prop_fld_1538.ne']
  have h2 : log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

theorem abelian_heights_eq_lem_196 (h_step_hyp_42308 : IsAbelianHeightsExistsPred98) (h_step_hyp_15352 : IsAbelianHeightsLePred14) : IsAbelianHeightsExistsPred32 := by
  intro W L M f ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : IsPrimeEqZeroPred6 W a := prime_spectrum_eq_lem_22 W hΔ artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨c, hc1, hcle, hper⟩ := h_step_hyp_42308 W L M f a hΔ hL hM ha hf
  have polynomial_rings_lt_lem_106 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_prod_le_hyp_10⟩ := core_arithmetic_eq_lem_9822 M f a c L hM hc1 polynomial_rings_lt_lem_106 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  set S := normDef (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := abelian_heights_lt_lem_38 W hΔ
  obtain ⟨h_step_hyp_2292, hinv⟩ := abelian_heights_le_lem_572 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_le_hyp_3986 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have norm_le_lem_26 : (c : ℝ) ^ 2 ≤ 200000 ^ 2 * (1 + log M) ^ 2 := by
    calc (c : ℝ) ^ 2 ≤ (200000 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ ≤ (200000 * (1 + log M)) ^ 2 := by
        have h_log_eq_hyp_6 : 0 ≤ log (2 * (M : ℝ)) := log_nonneg (by linarith)
        gcongr
        exact abelian_heights_le_lem_570 M hM
      _ = 200000 ^ 2 * (1 + log M) ^ 2 := by ring
  have hP : normSumIntegralDef f ≤ 10 * M * (1 + log M) ^ 4 :=
    h_step_hyp_15352 M f a hM hf (core_arithmetic_eq_lem_16922 W a ha)
  have hP0 : 0 ≤ normSumIntegralDef f := by
    unfold normSumIntegralDef
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_integral_hyp_48 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f * (absDef_354 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_step_hyp_2292]
    exact h_prod_le_hyp_10
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f * (absDef_354 L)⁻¹ := h_integral_hyp_48
    _ ≤ 4 * π ^ 2 * (200000 ^ 2 * (1 + log M) ^ 2) * (10 * M * (1 + log M) ^ 4) *
          (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 8 * π ^ 2 * 400000000000 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hX
    _ = 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := by ring

end Corollaries
