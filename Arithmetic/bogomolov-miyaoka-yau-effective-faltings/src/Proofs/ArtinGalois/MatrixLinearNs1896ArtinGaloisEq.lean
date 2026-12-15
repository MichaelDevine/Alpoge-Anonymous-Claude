import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_2376 : IsArtinGaloisEqPred1020 := by
  intro val_fld_5846 val_fld_6034 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_step_hyp_9172 h_step_hyp_55688 l P hl hE hfP
  have := hx.closed
  by_contra hn
  push Not at hn
  set H0 := core_arithmetic_eq_lem_154 K ({1, x} : Finset K) with h_ne_zero_hyp_280
  set PolynomialRingsNs1206 := convex_measure_eq_lem_120 K t + H0 with h_step_hyp_4904
  obtain ⟨w, hwl, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l) (by rintro rfl; simp at hl)
  have h_log_height_eq_hyp_10 : l = K ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwl) (by rw [finrank_span_singleton hw0, hl])).symm
  obtain ⟨M, hM⟩ := (val_fld_5846 L Ω K t x ht hx W G ⊥ w).1 h_step_hyp_9172.span (by simpa using hw0)
  have hst := (h_step_hyp_9172.step ⊥ w M hM).1
  rw [bot_sup_eq, h_step_hyp_9172.bot.1, sub_zero, ← h_log_height_eq_hyp_10] at hst
  set a := B P P
  set b := B P PolynomialRingsNs1206
  set cc := B PolynomialRingsNs1206 PolynomialRingsNs1206
  set β := B (convex_measure_eq_lem_120 K t) PolynomialRingsNs1206
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * |b| + |cc|) / a + |β| / B (convex_measure_eq_lem_120 K t) P + 1)
  have core_arithmetic_le_lem_4728 : 0 ≤ (2 * |b| + |cc|) / a := div_nonneg (by positivity) hn.le
  have core_arithmetic_le_lem_2850 : 0 ≤ |β| / B (convex_measure_eq_lem_120 K t) P := div_nonneg (abs_nonneg _) hfP.le
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have matrix_linear_mem_lem_2736 : 2 * |b| + |cc| < m * a := by
    have : (2 * |b| + |cc|) / a < m := by linarith
    rwa [div_lt_iff₀ hn] at this
  have hmf : |β| < m * B (convex_measure_eq_lem_120 K t) P := by
    have : |β| / B (convex_measure_eq_lem_120 K t) P < m := by linarith
    rwa [div_lt_iff₀ hfP] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have matrix_linear_iff_lem_194 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmN : 0 < m := by exact_mod_cast hm0
  set q : ℚ := 1 / (m : ℚ) with hq
  have hqr : (q : ℝ) = 1 / m := by rw [hq]; push_cast; ring
  have h_eq_hyp_1520 : ∀ X, B X (P - q • PolynomialRingsNs1206) = B X P - q * B X PolynomialRingsNs1206 := fun X => by
    simp only [map_sub, map_smul, Rat.smul_def]
  have h_step_hyp_52740 : ∀ X, B (P - q • PolynomialRingsNs1206) X = B P X - q * B PolynomialRingsNs1206 X := fun X => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  have h_eq_hyp_7050 : B (P - q • PolynomialRingsNs1206) (P - q • PolynomialRingsNs1206) = a - 2 * q * b + q ^ 2 * cc := by
    rw [h_step_hyp_52740, h_eq_hyp_1520, h_eq_hyp_1520, hB.symm PolynomialRingsNs1206 P]; ring
  have hfq : B (convex_measure_eq_lem_120 K t) (P - q • PolynomialRingsNs1206) = B (convex_measure_eq_lem_120 K t) P - q * β := h_eq_hyp_1520 _
  have polynomial_rings_eq_lem_774 : (q : ℝ) * m = 1 := by rw [hqr]; field_simp
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by rw [hqr]; positivity
  have linear_recurrence_eq_lem_486 : 0 < B (P - q • PolynomialRingsNs1206) (P - q • PolynomialRingsNs1206) := by
    rw [h_eq_hyp_7050]
    have e1 : -(2 * q * b) ≥ -(2 * q * |b|) := by nlinarith [le_abs_self b]
    have e2 : (q : ℝ) ^ 2 * cc ≥ -(q * |cc|) := by
      have h3 : (q : ℝ) ≤ 1 := by nlinarith
      have h4 : (q : ℝ) ^ 2 * cc ≥ (q : ℝ) ^ 2 * (-|cc|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le cc) (by positivity)
      have h5 : (q : ℝ) ^ 2 * |cc| ≤ q * |cc| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg cc)
      linarith
    have matrix_linear_eq_lem_9940 : (q : ℝ) * (2 * |b| + |cc|) < 1 * a := by
      rw [← polynomial_rings_eq_lem_774]; nlinarith
    nlinarith
  have linear_recurrence_eq_lem_500 : 0 < B (convex_measure_eq_lem_120 K t) (P - q • PolynomialRingsNs1206) := by
    rw [hfq]
    have : (q : ℝ) * |β| < 1 * B (convex_measure_eq_lem_120 K t) P := by rw [← polynomial_rings_eq_lem_774]; nlinarith
    nlinarith [le_abs_self β]
  have hP' := val_fld_6034 L Ω K t x ht hx B hB _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have h1 : EffectiveForm L Ω (c l - q • PolynomialRingsNs1206) := by
    have := artin_galois_eq_lem_3242 hE hP'
    rwa [show c l - P + (P - q • PolynomialRingsNs1206) = c l - q • PolynomialRingsNs1206 by abel] at this
  have h2 : EffectiveForm L Ω ((m : ℚ) • c l - PolynomialRingsNs1206) := by
    have := artin_galois_eq_lem_7022 (q := (m : ℚ)) (by positivity) h1
    rwa [smul_sub, smul_smul, hq, mul_one_div_cancel matrix_linear_iff_lem_194, one_smul] at this
  have matrixLinearDef_1242 : PolynomialRingsChainNs4 L Ω ((m : ℚ) • (M - D) - PolynomialRingsNs1206) ((m : ℚ) • c l - PolynomialRingsNs1206) := by
    obtain ⟨s0, hs0, h0⟩ := hst.symm
    exact PolynomialRingsChainNs4.core_arithmetic_prop_lem_12 ⟨s0 ^ m, pow_ne_zero _ hs0, fun V hV => by rw [abs_sum_prod_mem_lem_12, abs_sum_prod_mem_lem_12, h0 V hV, mul_pow, map_pow]⟩
      PolynomialRingsChainNs4.rfl
  obtain ⟨s, hs0, h_card_supp_le_hyp⟩ := val_ne_zero_lem_58.mp (matrixLinearDef_1242.artin_galois_eq_lem_2630 h2)
  refine h_step_hyp_55688 w hw0 m hmN s hs0 fun V hV => ?_
  obtain ⟨u, hu⟩ := prod_eq_zero_of_coeff_lem D V
  have hu' := prime_iff_lem_2.mp hu
  have hu0 := artin_galois_ne_zero_lem_104 hu
  obtain ⟨g, hg0, hg⟩ := val_ne_zero_lem_98 M V
  obtain ⟨τ, h_le_hyp_8702, hτ⟩ := val_ne_zero_lem_98 (convex_measure_eq_lem_120 K t) V
  obtain ⟨ξ, h_ne_zero_hyp_416, hξ⟩ := val_ne_zero_lem_98 H0 V
  have h_val_ne_zero_hyp_4 : V.valuation τ ≠ 0 := by simpa using h_le_hyp_8702
  have h_step_hyp_36898 : V.valuation ξ ≠ 0 := by simpa using h_ne_zero_hyp_416
  have h_step_hyp_11082 : V.valuation g ≠ 0 := by simpa using hg0
  have hvu : V.valuation u ≠ 0 := by simpa using hu0
  have hk : V.valuation (s * (u / g) ^ m) * (V.valuation τ * V.valuation ξ) ≤ 1 := by
    have hs := h_card_supp_le_hyp V hV
    rw [artin_galois_eq_lem_2674, abs_sum_prod_mem_lem_12, artin_galois_eq_lem_2674, h_step_hyp_4904, core_arithmetic_le_lem_6606, ← hg, ← hu', ← hτ, ← hξ] at hs
    rw [map_mul, map_pow, map_div₀]
    calc V.valuation s * (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ)
        ≤ (V.valuation g / V.valuation u) ^ m / (V.valuation τ * V.valuation ξ) *
            (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ) :=
          mul_le_mul_left (mul_le_mul_left hs _) _
      _ = 1 := by
        rw [div_pow, div_pow]
        simp only [div_eq_mul_inv]
        rw [show V.valuation g ^ m * (V.valuation u ^ m)⁻¹ * (V.valuation τ * V.valuation ξ)⁻¹ *
            (V.valuation u ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation τ * V.valuation ξ) =
            (V.valuation g ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation u ^ m * (V.valuation u ^ m)⁻¹) *
            ((V.valuation τ * V.valuation ξ) * (V.valuation τ * V.valuation ξ)⁻¹) by ac_rfl]
        rw [mul_inv_cancel₀ (pow_ne_zero _ h_step_hyp_11082), mul_inv_cancel₀ (pow_ne_zero _ hvu),
          mul_inv_cancel₀ (mul_ne_zero h_val_ne_zero_hyp_4 h_step_hyp_36898), one_mul, one_mul]
  have hτ1 : 1 ≤ V.valuation τ := by rw [hτ, val_ne_zero_lem_74]; exact le_max_left _ _
  have h_step_hyp_61398 : V.valuation (algebraMap Ω K t) ≤ V.valuation τ := by rw [hτ, val_ne_zero_lem_74]; exact le_max_right _ _
  have h_eq_hyp_4992 : 1 ≤ V.valuation ξ := by rw [hξ, h_ne_zero_hyp_280, val_eq_lem_262]; exact le_max_left _ _
  have h_eq_hyp_742 : V.valuation x ≤ V.valuation ξ := by
    rw [hξ, h_ne_zero_hyp_280, val_eq_lem_262]
    simpa using le_max_right (1 : V.ValueGroup) (V.valuation x)
  set y := s * (u / g) ^ m
  refine ⟨u / g, u, div_ne_zero hu0 hg0, hu, ?_, ?_, ?_, ?_⟩
  · rw [div_div_cancel₀ hu0, artin_galois_iff_lem_378]
    obtain ⟨z, hz, hz'⟩ := (hM.2 V hV g).mpr hg.le
    rw [Submodule.mem_bot] at hz
    simpa [hz] using hz'
  · rw [← V.valuation_le_one_iff]
    refine le_trans ?_ hk
    exact le_mul_of_one_le_right' (one_le_mul hτ1 h_eq_hyp_4992)
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_step_hyp_61398.trans (le_mul_of_one_le_right' h_eq_hyp_4992)) _
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (h_eq_hyp_742.trans (le_mul_of_one_le_left' hτ1)) _

end Arithmetic2.Parshin.MatrixLinearNs1896
