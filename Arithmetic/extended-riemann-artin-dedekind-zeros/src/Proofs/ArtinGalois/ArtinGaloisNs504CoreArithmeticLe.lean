module

public import Proofs.ArtinGalois.SchemesCurvesNs564Index

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs504

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_le_lem_2728 {x a η ℓ : ℝ} {N₁ m₁ : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hN : x ^ (2 * (a + 30)) ≤ N₁)
    (hm : (m₁ : ℝ) ≤ ℓ * x ^ (a + 30) + 1) (hℓ : 1 ≤ ℓ) (h_log_eq_hyp_4 : (N₁ : ℝ) * m₁ * η = ℓ) :
    (Real.sqrt N₁)⁻¹ * (Real.sqrt (N₁ * η))⁻¹ ≤ Real.sqrt 2 * x ^ (-(a + 30) / 2) ∧ (Real.sqrt N₁)⁻¹ ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ (a + 30) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hN' : u ^ 2 ≤ N₁ := by
    have h2 : x ^ (2 * (a + 30)) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    rwa [h2] at hN
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans (by nlinarith) hN'
  have hm0 : (0 : ℝ) < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h | h
    · rw [h] at h_log_eq_hyp_4
      simp at h_log_eq_hyp_4
      linarith
    · exact_mod_cast h
  have h_step_hyp_34784 : 1 / (2 * u) ≤ N₁ * η := by
    have h1 : (N₁ : ℝ) * η = ℓ / m₁ := by
      rw [eq_div_iff hm0.ne']
      linarith [h_log_eq_hyp_4]
    rw [h1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have h_eq_hyp_322 : u / 2 ≤ N₁ * (N₁ * η) := by
    have h3 : (N₁ : ℝ) * (1 / (2 * u)) ≤ N₁ * (N₁ * η) := mul_le_mul_of_nonneg_left h_step_hyp_34784 (by linarith)
    have h2 : u / 2 ≤ N₁ * (1 / (2 * u)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have h_le_hyp_14962 : 0 ≤ (N₁ : ℝ) * η := le_trans (by positivity) h_step_hyp_34784
  refine ⟨?_, ?_⟩
  · rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
    have hs : x ^ (-(a + 30) / 2) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_mul hx0, ← Real.rpow_neg hx0]
      ring_nf
    rw [hs]
    have h4 : (Real.sqrt (N₁ * (N₁ * η)))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h_eq_hyp_322)
    have h5 : (Real.sqrt (u / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_div' u (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]
    linarith
  · rw [inv_le_one₀ (Real.sqrt_pos.2 (by linarith))]
    exact Real.one_le_sqrt.2 hN1

theorem log_le_lem_630 (E : SchemesCurvesNs564 L) {a₀ q₀ : ℝ} (hβ : E.g.β = a₀ / q₀ ^ 3) (ha₀ : 0 < a₀) (hq₀ : 0 < q₀)
    {j : ℕ} (h : E.expDef_24 (j + 1) ≤ 2 * a₀) :
    (j : ℝ) + 1 ≤ Real.log (2 * q₀ ^ 3) / (E.N₁ * E.g.η) := by
  have hN : (0 : ℝ) < E.N₁ * E.g.η := mul_pos (by have := E.prop_fld_1156; positivity) E.g.val_fld_6058
  rw [le_div_iff₀ hN]
  unfold SchemesCurvesNs564.expDef_24 at h
  rw [hβ] at h
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have he : Real.exp (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η) ≤ 2 * q₀ ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq3] at h
    nlinarith [Real.exp_pos (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η)]
  have := (Real.le_log_iff_exp_le (by positivity)).2 he
  push_cast at this
  linarith

theorem log_eventually_lem_2 {x e q₀ : ℝ} (hx : 1 ≤ x) (polynomial_rings_eq_lem_774 : 1 ≤ q₀) (hq : q₀ ≤ 2 * x ^ e) :
    Real.log (2 * q₀ ^ 3) ≤ 3 + 3 * e * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log q₀ ≤ Real.log 2 + e * Real.log x := by
    have := Real.log_le_log (by linarith) hq
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 e).ne', Real.log_rpow hx0] at this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem core_arithmetic_le_lem_5772 {iN cN Sf Pm d J sF L₀ Λ F X s MatrixLinearNs2350 CoreArithmeticNs816 card_le_lem_296 CoreArithmeticNs1878 B : ℝ} (convexMeasureDef_912 : 0 ≤ iN) (h_le_hyp_2026 : 0 < cN)
    (h_finite_hyp_88 : Sf ≤ d * J * sF) (matrix_eq_zero_lem_168 : J = L₀ / (cN * cN)) (hQ : iN * cN⁻¹ ≤ CoreArithmeticNs1878) (hd : 0 ≤ d) (h_ne_zero_hyp_890 : 0 ≤ L₀)
    (h_lt_hyp_1648 : L₀ ≤ Λ) (h_ne_zero_hyp_998 : 0 ≤ sF) (hsF : sF ≤ F) (hF : F ≤ X) (h_step_hyp_1450 : Pm = F * s * MatrixLinearNs2350) (hs0 : 0 ≤ s)
    (hs : s ≤ card_le_lem_296) (h_le_hyp_11052 : 0 ≤ MatrixLinearNs2350) (h_step_hyp_14018 : MatrixLinearNs2350 ≤ CoreArithmeticNs816) (hfin : X ^ 2 * CoreArithmeticNs816 * d * Λ * CoreArithmeticNs1878 ≤ B) :
    iN * (Sf * (cN * Pm)) ≤ card_le_lem_296 * B := by
  have hF0 : 0 ≤ F := h_ne_zero_hyp_998.trans hsF
  have h_step_hyp_61424 : 0 ≤ X := hF0.trans hF
  have h_eq_hyp_4822 : 0 ≤ card_le_lem_296 := hs0.trans hs
  have h_le_hyp_2980 : 0 ≤ CoreArithmeticNs816 := h_le_hyp_11052.trans h_step_hyp_14018
  have h_ne_zero_hyp_604 : 0 ≤ CoreArithmeticNs1878 := le_trans (mul_nonneg convexMeasureDef_912 (inv_nonneg.2 h_le_hyp_2026.le)) hQ
  have hP0 : 0 ≤ Pm := by rw [h_step_hyp_1450]; exact mul_nonneg (mul_nonneg hF0 hs0) h_le_hyp_11052
  have h1 : iN * (Sf * (cN * Pm)) ≤ iN * (d * J * sF * (cN * Pm)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_finite_hyp_88 (mul_nonneg h_le_hyp_2026.le hP0)) convexMeasureDef_912
  have h2 : iN * (d * J * sF * (cN * Pm)) = (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := by
    rw [matrix_eq_zero_lem_168]
    field_simp
  have h3 : sF * Pm ≤ X ^ 2 * card_le_lem_296 * CoreArithmeticNs816 := by
    rw [h_step_hyp_1450]
    have h4 : F * s * MatrixLinearNs2350 ≤ F * card_le_lem_296 * CoreArithmeticNs816 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hF0) h_step_hyp_14018 h_le_hyp_11052 (mul_nonneg hF0 h_eq_hyp_4822)
    have h5 : sF * (F * s * MatrixLinearNs2350) ≤ F * (F * card_le_lem_296 * CoreArithmeticNs816) :=
      mul_le_mul hsF h4 (mul_nonneg (mul_nonneg hF0 hs0) h_le_hyp_11052) hF0
    have core_arithmetic_eq_lem_23628 : F * (F * card_le_lem_296 * CoreArithmeticNs816) ≤ X * (X * card_le_lem_296 * CoreArithmeticNs816) :=
      mul_le_mul hF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF h_eq_hyp_4822) h_le_hyp_2980)
        (mul_nonneg (mul_nonneg hF0 h_eq_hyp_4822) h_le_hyp_2980) h_step_hyp_61424
    nlinarith
  have h7 : (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) ≤ CoreArithmeticNs1878 * (d * Λ * (X ^ 2 * card_le_lem_296 * CoreArithmeticNs816)) :=
    mul_le_mul hQ (mul_le_mul (mul_le_mul_of_nonneg_left h_lt_hyp_1648 hd) h3 (mul_nonneg h_ne_zero_hyp_998 hP0)
      (mul_nonneg hd (h_ne_zero_hyp_890.trans h_lt_hyp_1648))) (mul_nonneg (mul_nonneg hd h_ne_zero_hyp_890) (mul_nonneg h_ne_zero_hyp_998 hP0)) h_ne_zero_hyp_604
  have h_dvd_hyp_98 : CoreArithmeticNs1878 * (d * Λ * (X ^ 2 * card_le_lem_296 * CoreArithmeticNs816)) = card_le_lem_296 * (X ^ 2 * CoreArithmeticNs816 * d * Λ * CoreArithmeticNs1878) := by ring
  calc iN * (Sf * (cN * Pm)) ≤ (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := h1.trans h2.le
    _ ≤ card_le_lem_296 * (X ^ 2 * CoreArithmeticNs816 * d * Λ * CoreArithmeticNs1878) := h7.trans h_dvd_hyp_98.le
    _ ≤ card_le_lem_296 * B := mul_le_mul_of_nonneg_left hfin h_eq_hyp_4822

theorem artin_galois_le_lem_1420 {iN artinGaloisDef_324 d CoreArithmeticNs2718 T Z y Pm F X s MatrixLinearNs2350 CoreArithmeticNs816 card_le_lem_296 B : ℝ} (h_le_hyp_12022 : 0 ≤ iN) (convexMeasureDef_912 : iN ≤ 1) (h_step_hyp_12324 : 0 ≤ artinGaloisDef_324)
    (h_mem_hyp_3966 : artinGaloisDef_324 ≤ Z) (hd : 0 ≤ d) (h_le_hyp_14556 : 0 ≤ CoreArithmeticNs2718) (h_eq_hyp_3408 : CoreArithmeticNs2718 ≤ Z) (val_fld_588 : 1 ≤ Z) (hT : Z ^ 3 ≤ T) (hy : Z⁻¹ ≤ y)
    (h_step_hyp_1450 : Pm = F * s * MatrixLinearNs2350) (hF0 : 0 ≤ F) (hF : F ≤ X) (hs0 : 0 ≤ s) (hs : s ≤ card_le_lem_296) (h_le_hyp_11052 : 0 ≤ MatrixLinearNs2350)
    (h_step_hyp_14018 : MatrixLinearNs2350 ≤ CoreArithmeticNs816) (hfin : X * CoreArithmeticNs816 * d * y ≤ B) :
    iN * (artinGaloisDef_324 * (d * (CoreArithmeticNs2718 * (T⁻¹ * Pm)))) ≤ card_le_lem_296 * B := by
  have h_diff_hyp : 0 < Z := by linarith
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h_eq_hyp_4822 : 0 ≤ card_le_lem_296 := hs0.trans hs
  have h_le_hyp_2980 : 0 ≤ CoreArithmeticNs816 := h_le_hyp_11052.trans h_step_hyp_14018
  have hP0 : 0 ≤ Pm := by rw [h_step_hyp_1450]; exact mul_nonneg (mul_nonneg hF0 hs0) h_le_hyp_11052
  have h_step_hyp_1450 : Pm ≤ X * card_le_lem_296 * CoreArithmeticNs816 := by
    rw [h_step_hyp_1450]
    exact mul_le_mul (mul_le_mul hF hs hs0 (hF0.trans hF)) h_step_hyp_14018 h_le_hyp_11052 (mul_nonneg (hF0.trans hF) h_eq_hyp_4822)
  have hZT : Z * Z * T⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ val_fld_2864, inv_mul_eq_div, le_div_iff₀ h_diff_hyp]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.2 h_diff_hyp.le) hy
  have h_log_le_hyp_390 : 0 ≤ T⁻¹ := inv_nonneg.2 val_fld_2864.le
  have h1 : iN * (artinGaloisDef_324 * (d * (CoreArithmeticNs2718 * (T⁻¹ * Pm)))) ≤ 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) :=
    mul_le_mul convexMeasureDef_912 (mul_le_mul h_mem_hyp_3966 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_eq_hyp_3408
      (mul_nonneg h_log_le_hyp_390 hP0)) hd) (mul_nonneg hd (mul_nonneg h_le_hyp_14556 (mul_nonneg h_log_le_hyp_390 hP0))) h_diff_hyp.le)
      (mul_nonneg h_step_hyp_12324 (mul_nonneg hd (mul_nonneg h_le_hyp_14556 (mul_nonneg h_log_le_hyp_390 hP0)))) zero_le_one
  have h2 : 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) = (Z * Z * T⁻¹) * (d * Pm) := by ring
  have h3 : (Z * Z * T⁻¹) * (d * Pm) ≤ y * (d * (X * card_le_lem_296 * CoreArithmeticNs816)) :=
    mul_le_mul (hZT.trans hy) (mul_le_mul_of_nonneg_left h_step_hyp_1450 hd) (mul_nonneg hd hP0) hy0
  have h4 : y * (d * (X * card_le_lem_296 * CoreArithmeticNs816)) = card_le_lem_296 * (X * CoreArithmeticNs816 * d * y) := by ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ card_le_lem_296 * B := mul_le_mul_of_nonneg_left hfin h_eq_hyp_4822

end ArtinDedekindLSeries.ArtinGaloisNs150.ArtinGaloisNs504

end
