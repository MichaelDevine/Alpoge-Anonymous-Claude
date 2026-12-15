module
public import Proofs.MatrixLinear.CorollariesNormExistsPred26

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem abelian_heights_lt_lem_64 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem abelian_heights_le_lem_1062 (δ : ℝ) (hδ : 0 < δ) (M : ℕ) (hM : 1 ≤ M) :
    log (2 * M) ^ 2 ≤ 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_ne_hyp_404 : (0 : ℝ) ≤ 2 * M := by positivity
  have h_log_le_hyp_998 : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have hle : log (2 * M) ≤ (2 * M : ℝ) ^ (δ / 4) / (δ / 4) :=
    log_le_rpow_div h_ne_hyp_404 (by positivity)
  calc log (2 * M) ^ 2 ≤ ((2 * M : ℝ) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ h_log_le_hyp_998 hle 2
    _ = 16 / δ ^ 2 * ((2 * M : ℝ) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2) := by
      have hsq : ((2 * M : ℝ) ^ (δ / 4)) ^ 2 = (2 * M : ℝ) ^ (δ / 2) := by
        rw [← rpow_mul_natCast h_ne_hyp_404]
        ring_nf
      rw [hsq, mul_rpow (by norm_num) (by positivity)]
      ring

private theorem abelian_heights_le_lem_278 (hA : IsAbelianHeightsLePred80) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : IsAbelianHeightsEqPred336 W L) (hS : 0 < normDef W) :
    0 < absDef_354 L ∧ (absDef_354 L)⁻¹ ≤ 2 * normDef W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  rw [rpow_neg hS.le] at h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 < (1 / 2) * (normDef W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_step_hyp_2292 : 0 < absDef_354 L := polynomial_rings_le_of_mvpoly_poly_lem_152.trans_le h
  refine ⟨h_step_hyp_2292, ?_⟩
  rw [inv_le_comm₀ h_step_hyp_2292 (by positivity)]
  calc (2 * normDef W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (normDef W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ absDef_354 L := h

theorem abelian_heights_eq_lem_3050 : IsMatrixLinearEqPred1196 := by
  intro h_mem_hyp_4378 hCoeff h_step_hyp_42308 h_step_hyp_31798 h_step_hyp_15352 h_step_hyp_32798 δ hδ
  obtain ⟨CoreArithmeticNs782, prop_fld_2190⟩ := h_step_hyp_42308
  obtain ⟨LinearRecurrenceNatNs8, h_mvpoly_poly_ne_zero_hyp_6⟩ := h_step_hyp_15352 (δ / 2) (by positivity)
  refine ⟨4 * π ^ 2 * (CoreArithmeticNs782 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max LinearRecurrenceNatNs8 0 * 2, ?_⟩
  intro W L M f ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hf⟩
  set a := (W.baseChange ℚ).LFunction
  have ha : IsPrimeEqZeroPred6 W a := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨c, hc1, hcle, hper⟩ := prop_fld_2190 W L M f a hΔ hL hM ha hf
  have polynomial_rings_lt_lem_106 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_prod_le_hyp_10⟩ := h_step_hyp_31798 M f a c L hM hc1 polynomial_rings_lt_lem_106 hf hper
  refine ⟨c, D, hc1, hper, hD, ?_⟩
  have hS := abelian_heights_lt_lem_64 W hΔ
  obtain ⟨h_step_hyp_2292, hinv⟩ := abelian_heights_le_lem_278 h_step_hyp_32798 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_lt_hyp_2154 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have norm_le_lem_26 : (c : ℝ) ^ 2 ≤ CoreArithmeticNs782 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2)) := by
    calc (c : ℝ) ^ 2 ≤ (CoreArithmeticNs782 * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = CoreArithmeticNs782 ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abelian_heights_le_lem_1062 δ hδ M hM) (sq_nonneg _)
  have hP : normSumIntegralDef f ≤ max LinearRecurrenceNatNs8 0 * (M : ℝ) ^ (1 + δ / 2) :=
    (h_mvpoly_poly_ne_zero_hyp_6 M f a hM hf (hCoeff W a ha)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hP0 : 0 ≤ normSumIntegralDef f := by
    unfold normSumIntegralDef
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_lt_hyp_1442 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add h_lt_hyp_2154]; ring_nf
  have h_integral_hyp_48 : (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f * (absDef_354 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_step_hyp_2292]
    exact h_prod_le_hyp_10
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f * (absDef_354 L)⁻¹ := h_integral_hyp_48
    _ ≤ 4 * π ^ 2 * (CoreArithmeticNs782 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2) * (M : ℝ) ^ (δ / 2))) *
          (max LinearRecurrenceNatNs8 0 * (M : ℝ) ^ (1 + δ / 2)) *
          (2 * normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 4 * π ^ 2 * (CoreArithmeticNs782 ^ 2 * (16 / δ ^ 2 * 2 ^ (δ / 2))) * max LinearRecurrenceNatNs8 0 * 2 *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) *
          normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) := by ring
    _ = _ := by rw [h_lt_hyp_1442]

end Corollaries
