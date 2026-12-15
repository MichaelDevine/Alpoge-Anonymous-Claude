module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2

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

private theorem abelian_heights_le_lem_558 (n M : ℕ) (hM : 1 ≤ M) :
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
  have h_norm_lt_hyp_22 : 16 / (1 / ((n : ℝ) + 1)) ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  calc log (2 * M) ^ 2
      ≤ 16 / (1 / ((n : ℝ) + 1)) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := abelian_heights_le_lem_1062 _ hδ M hM
    _ = 16 * ((n : ℝ) + 1) ^ 2 * 2 ^ (1 / ((n : ℝ) + 1) / 2) *
          (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by rw [h_norm_lt_hyp_22]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (1 / ((n : ℝ) + 1) / 2) := by ring

private theorem abelian_heights_le_lem_278 (hA : IsAbelianHeightsLePred80) (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (hL : IsAbelianHeightsEqPred336 W L) (hS : 0 < normDef W) :
    0 < absDef_354 L ∧ (absDef_354 L)⁻¹ ≤ 2 * normDef W ^ (1 / 6 : ℝ) := by
  have h := hA W L hL
  have hpos : 0 < normDef W ^ (1 / 6 : ℝ) := rpow_pos_of_pos hS _
  rw [rpow_neg hS.le] at h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 < (1 / 2) * (normDef W ^ (1 / 6 : ℝ))⁻¹ := by positivity
  have h_step_hyp_2292 : 0 < absDef_354 L := polynomial_rings_le_of_mvpoly_poly_lem_152.trans_le h
  refine ⟨h_step_hyp_2292, ?_⟩
  rw [inv_le_comm₀ h_step_hyp_2292 (by positivity)]
  calc (2 * normDef W ^ (1 / 6 : ℝ))⁻¹ = (1 / 2) * (normDef W ^ (1 / 6 : ℝ))⁻¹ := by
        ring
    _ ≤ absDef_354 L := h

theorem abelian_heights_eq_lem_1230 : IsAbelianHeightsEqPred1000 := by
  intro c P h_mem_hyp_4378 hCoeff h_step_hyp_42308 h_step_hyp_31798 h_step_hyp_15352 h_step_hyp_32798 n W L M f ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, hL, hM, hf⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_step_hyp_59250
  set a := (W.baseChange ℚ).LFunction
  have ha : IsPrimeEqZeroPred6 W a := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  obtain ⟨c', hc1, hcle, hper⟩ := h_step_hyp_42308 W L M f a hΔ hL hM ha hf
  have polynomial_rings_lt_lem_106 : a 1 ≠ 0 := by rw [ha.2.1]; norm_num
  obtain ⟨D, hD, h_prod_le_hyp_10⟩ := h_step_hyp_31798 M f a c' L hM hc1 polynomial_rings_lt_lem_106 hf hper
  refine ⟨c', D, hc1, hper, hD, ?_⟩
  set S := normDef (W.map (Int.castRingHom ℂ))
  have hS : 0 < S := abelian_heights_lt_lem_64 W hΔ
  obtain ⟨h_step_hyp_2292, hinv⟩ := abelian_heights_le_lem_278 h_step_hyp_32798 _ L hL hS
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_lt_hyp_2154 : (0 : ℝ) < M := by linarith
  have hc0 : (0 : ℝ) ≤ c' := by positivity
  have norm_le_lem_26 : (c' : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    calc (c' : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abelian_heights_le_lem_558 n M hM) (sq_nonneg _)
  have matrix_linear_eq_lem_5150 : (1 : ℝ) + 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 + δ / 2 := by
    rw [h_step_hyp_59250]
    push_cast
    field_simp
    ring
  have hP : normSumIntegralDef f ≤ (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2) := by
    have h := h_step_hyp_15352 (2 * n + 1) M f a hM hf (hCoeff W a ha)
    rwa [matrix_linear_eq_lem_5150] at h
  have hP0 : 0 ≤ normSumIntegralDef f := by
    unfold normSumIntegralDef
    exact finsum_nonneg fun _ => MeasureTheory.integral_nonneg fun _ => by positivity
  have h_lt_hyp_1442 : (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2) = (M : ℝ) ^ (1 + δ) := by
    rw [← rpow_add h_lt_hyp_2154]; ring_nf
  have h_integral_hyp_48 : (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * normSumIntegralDef f * (absDef_354 L)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ h_step_hyp_2292]
    exact h_prod_le_hyp_10
  have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hX : 0 ≤ (c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ) *
      S ^ (1 / 6 : ℝ) := by positivity
  calc (D : ℝ) ≤ 4 * π ^ 2 * (c' : ℝ) ^ 2 * normSumIntegralDef f * (absDef_354 L)⁻¹ := h_integral_hyp_48
    _ ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((P (2 * n + 1) : ℝ) * (M : ℝ) ^ (1 + δ / 2)) * (2 * S ^ (1 / 6 : ℝ)) := by
      gcongr
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          ((M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (1 + δ / 2)) * S ^ (1 / 6 : ℝ)) := by ring
    _ = 256 * π ^ 2 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) := by rw [h_lt_hyp_1442]
    _ ≤ 2560 * ((c : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (P (2 * n + 1) : ℝ) *
          (M : ℝ) ^ (1 + δ) * S ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    _ = _ := by
      unfold abelianHeightsDef_738
      push_cast
      ring

end Corollaries
