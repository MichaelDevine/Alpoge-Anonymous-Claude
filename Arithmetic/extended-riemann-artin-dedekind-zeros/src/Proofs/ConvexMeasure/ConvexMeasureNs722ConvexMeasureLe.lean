module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2068LogLe1630
public import Proofs.ConvexMeasure.ConvexMeasureNs2068ConvexMeasureLe
public import Proofs.ConvexMeasure.FilterConvexMeasureLePart2
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.CoreArithmetic.CoreArithmeticNs2196CoreArithmetic2004

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs722

theorem convex_measure_le_lem_1406 {P Θ u e₁ e₂ a b S : ℝ} (hΘ : 100 ≤ Θ) (hP : 1 ≤ P) (hu0 : 0 < u)
    (h_supp_sum_mem_hyp_8 : u * (P * Θ ^ 2) ≤ 1) (he₁ : 0 ≤ e₁) (h_step_hyp_43504 : e₁ ≤ u) (he₂ : 0 ≤ e₂) (h_eq_hyp_1890 : e₂ ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P) (hS : 0 < S) :
    (a + b) * (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) +
      (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) ^ 2 / 2 ≤ 1 / 2 := by
  have h_dvd_hyp_98 : 8 * S * (u ^ 2 / (8 * S)) = u ^ 2 := by field_simp
  rw [h_dvd_hyp_98, Real.sqrt_sq hu0.le]
  set E := 2 * (e₁ + e₂ + 4 * u) + u with hE
  have h_step_hyp_4904 : 0 ≤ E := by rw [hE]; linarith
  have h_le_hyp_760 : E ≤ 13 * u := by rw [hE]; linarith
  have h_le_hyp_2356 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_13016 : u * P * 10000 ≤ 1 := by
    have h1 : u * P * 10000 ≤ u * P * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left h_le_hyp_2356 (mul_nonneg hu0.le (by linarith))
    nlinarith
  have hu : u * 10000 ≤ 1 := by nlinarith
  have h1 : (a + b) * E ≤ (2 * P) * (13 * u) :=
    mul_le_mul (by linarith) h_le_hyp_760 h_step_hyp_4904 (by linarith)
  have h2 : E ^ 2 ≤ (13 * u) ^ 2 := pow_le_pow_left₀ h_step_hyp_4904 h_le_hyp_760 2
  nlinarith

theorem convex_measure_lt_lem_20 {G u Λ B₁ B₂ : ℝ} (hG : 100 ≤ G) (hu0 : 0 < u) (hu1 : u ≤ 1) (huG : 1 ≤ u * G)
    (hΛ : G ^ 13 ≤ Λ) (hB₁ : B₁ ≤ G ^ 2) (hB₂ : B₂ ≤ G ^ 2) :
    1 / 2 + (B₁ + B₂ + 2000 * (G ^ 2 + 2 * u) * (2 * (G ^ 2 + 2 * u) / u)) /
      (u ^ 2 / (8 * (G ^ 2 + 2 * u)) * Λ) < 1 := by
  set S := G ^ 2 + 2 * u with h_step_hyp_43226
  have val_fld_4718 : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hS1 : G ^ 2 ≤ S := by rw [h_step_hyp_43226]; linarith
  have val_fld_3972 : S ≤ 3 * G ^ 2 := by rw [h_step_hyp_43226]; linarith
  have hS0 : 0 < S := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have hinv : 1 / u ≤ G := by rw [div_le_iff₀ hu0]; linarith
  have hnum : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 2 * G ^ 2 + 4000 * S ^ 2 * G := by
    have e : 2000 * S * (2 * S / u) = 4000 * S ^ 2 * (1 / u) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4000 * S ^ 2)
    linarith
  have h_ideal_hyp_96 : S ^ 2 ≤ 9 * G ^ 4 := by nlinarith
  have h_mem_hyp_3568 : 2 * G ^ 2 + 4000 * S ^ 2 * G ≤ 36002 * G ^ 5 := by
    have h1 : 4000 * S ^ 2 * G ≤ 36000 * G ^ 5 := by nlinarith
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 5 := by
      have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hu2 : 1 ≤ u ^ 2 * G ^ 2 := by nlinarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < u ^ 2 / (8 * S) * Λ := by positivity
  have val_fld_2790 : (100000000 : ℝ) ≤ G ^ 4 := by nlinarith
  have h_eq_hyp_322 : 16 * S * (36002 * G ^ 5) * G ^ 2 < Λ := by
    have h1 : 16 * S * (36002 * G ^ 5) * G ^ 2 ≤ 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 := by
      have : 0 ≤ (36002 * G ^ 5) * G ^ 2 := by positivity
      nlinarith
    have h2 : 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 = 1728096 * G ^ 9 := by ring
    have h3 : 1728096 * G ^ 9 < G ^ 4 * G ^ 9 := by
      have : 0 < G ^ 9 := by positivity
      nlinarith
    have h4 : G ^ 4 * G ^ 9 = G ^ 13 := by ring
    linarith
  have h_eq_hyp_7502 : (B₁ + B₂ + 2000 * S * (2 * S / u)) / (u ^ 2 / (8 * S) * Λ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hN : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 36002 * G ^ 5 := hnum.trans h_mem_hyp_3568
    have val_fld_4070 : 0 ≤ 36002 * G ^ 5 := by positivity
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : Λ ≤ u ^ 2 * G ^ 2 * Λ := by nlinarith
    have e : 1 / 2 * (u ^ 2 / (8 * S) * Λ) = u ^ 2 * Λ / (16 * S) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * S)]
    have h5 : 16 * S * (36002 * G ^ 5) * G ^ 2 < u ^ 2 * G ^ 2 * Λ := lt_of_lt_of_le h_eq_hyp_322 polynomial_rings_le_of_mvpoly_poly_lem_152
    have core_arithmetic_eq_lem_23628 : (B₁ + B₂ + 2000 * S * (2 * S / u)) * (16 * S) ≤ 36002 * G ^ 5 * (16 * S) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h7 : 36002 * G ^ 5 * (16 * S) * G ^ 2 < u ^ 2 * Λ * G ^ 2 := by linarith
    have h_le_hyp_12298 : 0 < G ^ 2 := by positivity
    have h_dvd_hyp_98 := lt_of_mul_lt_mul_right h7 h_le_hyp_12298.le
    linarith
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs722

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_le_lem_782 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : CoreArithmeticNs3364, ConvexMeasureNs1330 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q' α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ B : towerBound → MatrixLinearNs796 (κ := κ) Q', MatrixLinearNs1134 B →
      5 * κ * (ArtinGaloisNs2082 m : ℝ) * (artinGaloisDef_1432 - ε / 2) - 1 ≤
        tensorLiouvilleDef_126 ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) := by
  obtain ⟨IsMatrixLinearExistsPred476, matrix_deriv_coeff_eq_lem, ha⟩ := ConvexMeasureNs2068.log_le_lem_1592 hH
  obtain ⟨LinearRecurrenceNatNs8, cp, hp⟩ := ConvexMeasureNs2068.log_le_lem_1450 hH
  obtain ⟨cs, hs⟩ := convex_measure_le_lem_164 (IsMatrixLinearExistsPred476 + 2) 0
  refine ⟨IsMatrixLinearExistsPred476 + LinearRecurrenceNatNs8, matrix_deriv_coeff_eq_lem + cp + cs + 416, ?_⟩
  intro w sc g hE ε Θ r κ m N val_fld_4070 ϖ i₀ kl val_fld_1420 hS R' h_le_hyp_4870 h_le_hyp_972 sc' h_exp_le_hyp_114 hω hT hG hn Q' h_lt_hyp_2238 h_eq_hyp_7536 h_step_hyp_40828 K J' B hB
  have h_mem_hyp_3552 := hE.convex_measure_le_lem_1900
  have matrix_eq_lem_2288 : ConvexMeasureNs1216 ((g.β * sc.T) ^ matrix_deriv_coeff_eq_lem) Q' := h_eq_hyp_7536.mono (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  have hfp : ConvexMeasureNs1216 ((g.β * sc.T) ^ cp) Q' := h_eq_hyp_7536.mono (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  obtain ⟨⟨R₁, B₁, e₁, hx, hR₁, hB₁, he₁⟩, ⟨R₂, B₂, e₂, hy, hR₂, hB₂, he₂⟩, hnx, hny⟩ :=
    ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) R' h_le_hyp_4870 h_le_hyp_972 sc'
      (h_exp_le_hyp_114.mono (by omega)) hω hT hG hn Q' matrix_eq_lem_2288 h_step_hyp_40828 K J' B hB
  have hM := hp w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) R' h_le_hyp_4870 h_le_hyp_972
    sc' (h_exp_le_hyp_114.mono (by omega)) hω hT hG hn Q' hfp h_step_hyp_40828 K J' B hB
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := h_le_hyp_13692.trans sc.polynomial_rings_le_lem_1844
  have hu0 : 0 < ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 := log_abs_le_lem_178 sc 5
  have h_lt_hyp_2108 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := matrix_linear_le_lem_866 sc 4
  have h_step_hyp_4510 : sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := sc.T) (by linarith) (show (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    unfold ConvexMeasureNs1482.tendstoDef
    exact h
  have huG : 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 * sc.G := by
    have h1 : 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 * sc.T := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at h_step_hyp_4510
      linarith [mul_comm sc.T (ConvexMeasureNs1482.tendstoDef sc 5)]
    have h2 : ConvexMeasureNs1482.tendstoDef sc 5 * sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 * sc.G := mul_le_mul_of_nonneg_left sc.polynomial_rings_le_lem_1844 hu0.le
    linarith
  have hΛ : (sc.G ^ 32) ^ 13 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hE.prop_fld_1558
  have h_le_hyp_6448 : sc.G ≤ sc.G ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_hyp_14158 : (100 : ℝ) ≤ sc.G ^ 32 := h_le_hyp_64.trans h_le_hyp_6448
  have h_le_hyp_6300 : 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 * sc.G ^ 32 := huG.trans (mul_le_mul_of_nonneg_left h_le_hyp_6448 hu0.le)
  have hR₁' : R₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₁
  have hR₂' : R₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_le_hyp_14144 : B₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₁
  have h_le_hyp_7254 : B₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := hs sc Θ hS.core_arithmetic_le_lem_686 (le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) hS.prop_fld_538)
  have hP1 : (1 : ℝ) ≤ Θ ^ IsMatrixLinearExistsPred476 := one_le_pow₀ h_le_hyp_10286
  have h_supp_sum_mem_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 5 * (Θ ^ IsMatrixLinearExistsPred476 * Θ ^ 2) ≤ 1 := by
    rw [← pow_add]
    have : 0 ≤ Θ ^ (IsMatrixLinearExistsPred476 + 2) := by positivity
    simp only [pow_zero] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    nlinarith
  have h_le_hyp_7030 : 0 ≤ e₁ := by obtain ⟨z, -, hz⟩ := hx; exact dist_nonneg.trans hz
  have h_eq_hyp_3684 : 0 ≤ e₂ := by obtain ⟨z, -, hz⟩ := hy; exact dist_nonneg.trans hz
  have hS0 : 0 < (sc.G ^ 32) ^ 2 + 2 * ConvexMeasureNs1482.tendstoDef sc 5 := by positivity
  have hK : 0 < ConvexMeasureNs1482.tendstoDef sc 5 ^ 2 / (8 * ((sc.G ^ 32) ^ 2 + 2 * ConvexMeasureNs1482.tendstoDef sc 5)) := by positivity
  have hD := ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs2196.core_arithmetic_prop_lem_2004 w hx hy hu0 (by linarith : R₁ + 2 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * ConvexMeasureNs1482.tendstoDef sc 5)
    (by linarith : R₂ + 2 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * ConvexMeasureNs1482.tendstoDef sc 5) hK sc.ω hM (by norm_num)
    (ConvexMeasureNs722.convex_measure_lt_lem_20 h_le_hyp_14158 hu0 hu1 h_le_hyp_6300 hΛ h_le_hyp_14144 h_le_hyp_7254)
  have hL := ConvexMeasureNs722.convex_measure_le_lem_1406 hS.core_arithmetic_le_lem_686 hP1 hu0 h_supp_sum_mem_hyp_8 h_le_hyp_7030 (he₁.trans h_lt_hyp_2108) h_eq_hyp_3684 (he₂.trans h_lt_hyp_2108)
    (convex_measure_eq_zero_lem_728 _) hnx (convex_measure_eq_zero_lem_728 _) hny hS0
  linarith

end ArtinDedekindLSeries.Filter
