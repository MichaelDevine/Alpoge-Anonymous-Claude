module
public import Proofs.ArtinGalois.ArtinGaloisNs748LogLe1606

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3330

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748 ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

namespace ArtinGaloisNs1590

theorem log_sqrt_le_lem_16 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + w) = 2 * Real.log (Real.sqrt (1 + w)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + w) ≤ 1 + Real.sqrt w := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
  rw [h2]
  linarith

theorem log_le_lem_1472 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ^ 2 ≤ 4 * w := by
  have h1 := log_sqrt_le_lem_16 hw
  have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + w) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (2 * Real.sqrt w) ^ 2 = 4 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
    ring
  linarith

theorem abelian_heights_le_of_log_lem_6 {C₀ artinGaloisDef_1328 R IsAbsLtPred38 Λ b : ℝ} (hC₀ : 0 < C₀) (h_ne_hyp_148 : 1 ≤ artinGaloisDef_1328) (hR : 1 ≤ R) (h_le_hyp_3636 : 0 ≤ IsAbsLtPred38)
    (h_le_hyp_6862 : 0 ≤ Λ) (polynomial_rings_lt_lem_106 : 1 ≤ IsAbsLtPred38 + 1 + Λ)
    (hb : b ≤ 2 * artinGaloisDef_1328 * (IsAbsLtPred38 + R * Λ + 1 + 2 * C₀ * artinGaloisDef_1328 * R * Λ ^ 2) + (R + 8 * C₀ * artinGaloisDef_1328 * R)) :
    b ≤ (12 * C₀ + 7) * artinGaloisDef_1328 ^ 2 * R * (IsAbsLtPred38 + 1 + Λ) ^ 2 := by
  set a := IsAbsLtPred38 + 1 + Λ with ha
  have h_step_hyp_42998 : IsAbsLtPred38 ≤ a := by linarith only [ha, h_le_hyp_6862]
  have h_step_hyp_22346 : Λ ≤ a := by linarith only [ha, h_le_hyp_3636]
  have h_step_hyp_14068 : 0 ≤ R := by linarith only [hR]
  have h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328 := by linarith only [h_ne_hyp_148]
  have ha0 : 0 ≤ a := by linarith only [polynomial_rings_lt_lem_106]
  set q := artinGaloisDef_1328 ^ 2 * R * a ^ 2 with hq
  have hA : a ≤ a ^ 2 := by nlinarith only [polynomial_rings_lt_lem_106]
  have hcc : artinGaloisDef_1328 ≤ artinGaloisDef_1328 ^ 2 := by nlinarith only [h_ne_hyp_148]
  have hm : artinGaloisDef_1328 * a ≤ artinGaloisDef_1328 ^ 2 * a ^ 2 := mul_le_mul hcc hA ha0 (sq_nonneg artinGaloisDef_1328)
  have h_step_hyp_16228 : artinGaloisDef_1328 ^ 2 * a ^ 2 ≤ q := by
    have e : q = (artinGaloisDef_1328 ^ 2 * a ^ 2) * R := by rw [hq]; ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  have hca : artinGaloisDef_1328 * a ≤ q := hm.trans h_step_hyp_16228
  have h_le_hyp_14000 : artinGaloisDef_1328 * R * a ≤ q := by
    have e1 : artinGaloisDef_1328 * R * a = R * (artinGaloisDef_1328 * a) := by ring
    have e2 : q = R * (artinGaloisDef_1328 ^ 2 * a ^ 2) := by rw [hq]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm h_step_hyp_14068
  have t1 : artinGaloisDef_1328 * IsAbsLtPred38 ≤ q := (mul_le_mul_of_nonneg_left h_step_hyp_42998 h_step_hyp_40126).trans hca
  have t2 : artinGaloisDef_1328 * R * Λ ≤ q := (mul_le_mul_of_nonneg_left h_step_hyp_22346 (mul_nonneg h_step_hyp_40126 h_step_hyp_14068)).trans h_le_hyp_14000
  have matrix_linear_le_lem_2088 : artinGaloisDef_1328 ≤ q := (le_mul_of_one_le_right h_step_hyp_40126 polynomial_rings_lt_lem_106).trans hca
  have matrix_linear_lt_lem_352 : artinGaloisDef_1328 ^ 2 * R * Λ ^ 2 ≤ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_le_hyp_6862 h_step_hyp_22346 2) (mul_nonneg (sq_nonneg _) h_step_hyp_14068)
  have matrix_linear_prop_lem_1706 : artinGaloisDef_1328 * R ≤ q := (le_mul_of_one_le_right (mul_nonneg h_step_hyp_40126 h_step_hyp_14068) polynomial_rings_lt_lem_106).trans h_le_hyp_14000
  have matrix_linear_eq_lem_12402 : R ≤ q := (le_mul_of_one_le_left h_step_hyp_14068 h_ne_hyp_148).trans matrix_linear_prop_lem_1706
  have finrank_card_exists_lem := mul_le_mul_of_nonneg_left matrix_linear_lt_lem_352 hC₀.le
  have h_eq_hyp_7782 := mul_le_mul_of_nonneg_left matrix_linear_prop_lem_1706 hC₀.le
  have e : 2 * artinGaloisDef_1328 * (IsAbsLtPred38 + R * Λ + 1 + 2 * C₀ * artinGaloisDef_1328 * R * Λ ^ 2) + (R + 8 * C₀ * artinGaloisDef_1328 * R) =
      2 * (artinGaloisDef_1328 * IsAbsLtPred38) + 2 * (artinGaloisDef_1328 * R * Λ) + 2 * artinGaloisDef_1328 + 4 * (C₀ * (artinGaloisDef_1328 ^ 2 * R * Λ ^ 2)) + R +
        8 * (C₀ * (artinGaloisDef_1328 * R)) := by ring
  have e' : (12 * C₀ + 7) * artinGaloisDef_1328 ^ 2 * R * a ^ 2 = 12 * (C₀ * q) + 7 * q := by rw [hq]; ring
  rw [e']
  rw [e] at hb
  linarith only [hb, t1, t2, matrix_linear_le_lem_2088, finrank_card_exists_lem, matrix_linear_eq_lem_12402, h_eq_hyp_7782]

end ArtinGaloisNs1590

open ArtinGaloisNs1590 in
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] in
theorem log_le_lem_1632 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ), CoreArithmeticNs134 h artinGaloisDef_1328 m0 →
    ∀ (p : CoreArithmeticNs226 L) (s : MatrixLinearStateNs h p) (x : h.W.M.F) (R B MatrixLinearNs2280 δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      s.mvpolyPolySuppDef ≤ MatrixLinearNs2280 → h.IsRat x R (B + R * Real.log (2 * R * (1 + h.galoisLogCardDef p * MatrixLinearNs2280) / δ)) →
      norm_integral_eq_of_measurable_lem (absDef_564 x) * (1 + h.galoisLogCardDef p * MatrixLinearNs2280) ≤ δ →
      (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ x) s.IsConvexMeasureExistsPred2 ≤
        C * artinGaloisDef_1328 ^ 2 * R * (max B 0 + 1 + Real.log (2 * R * (1 + MatrixLinearNs2280) / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := log_le_lem_1606 (L := L)
  refine ⟨12 * C₀ + 7, by linarith only [hC₀], ?_⟩
  intro h artinGaloisDef_1328 m0 hL p s x R B MatrixLinearNs2280 δ hR hδ hδ1 hlen hx h_step_hyp_16176
  set w := h.galoisLogCardDef p with h_step_hyp_2108
  have prop_fld_2202 : 100 ≤ artinGaloisDef_1328 := hL.hundred
  have h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328 := by linarith only [prop_fld_2202]
  have h_step_hyp_14068 : 0 ≤ R := by linarith only [hR]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card h.D :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr h.b.index_nonempty)
  have hdc : (Fintype.card h.D : ℝ) ≤ artinGaloisDef_1328 := hL.convex_measure_le_lem_1108
  have hP2 : (2 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.two_le
  have h_log_le_hyp_12 : Real.log 2 ≤ Real.log (p.1.P : ℕ) := Real.log_le_log (by norm_num) hP2
  have h_log_eq_hyp_6 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have h_deriv_hyp_20 : w = Real.log (p.1.P : ℕ) / Fintype.card h.D := rfl
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < Fintype.card h.D := by linarith only [core_arithmetic_eq_lem_3242]
  have hw0 : 0 < w := by
    rw [h_deriv_hyp_20]
    exact div_pos (by linarith only [h_log_eq_hyp_6, h_log_le_hyp_12]) core_arithmetic_exists_lem_828
  have hwc : 1 ≤ 2 * artinGaloisDef_1328 * w := by
    rw [h_deriv_hyp_20, mul_div_assoc', le_div_iff₀ core_arithmetic_exists_lem_828]
    have := mul_le_mul_of_nonneg_left (le_of_lt (h_log_eq_hyp_6.trans_le h_log_le_hyp_12)) h_step_hyp_40126
    linarith only [this, hdc]
  have hlen0 : 0 ≤ s.mvpolyPolySuppDef := s.artin_galois_le_lem_98
  have h_le_hyp_2202 : 0 ≤ MatrixLinearNs2280 := le_trans hlen0 hlen
  have h_le_hyp_1358 : 0 ≤ w * MatrixLinearNs2280 := mul_nonneg hw0.le h_le_hyp_2202
  have h_le_hyp_5364 : 0 ≤ w * s.mvpolyPolySuppDef := mul_nonneg hw0.le hlen0
  have hwl : w * s.mvpolyPolySuppDef ≤ w * MatrixLinearNs2280 := mul_le_mul_of_nonneg_left hlen hw0.le
  have h_le_hyp_14472 : norm_integral_eq_of_measurable_lem (absDef_564 x) * (1 + w * s.mvpolyPolySuppDef) ≤ 1 := by
    have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (absDef_564 x) := convex_measure_eq_zero_lem_728 _
    have h2 : norm_integral_eq_of_measurable_lem (absDef_564 x) * (1 + w * s.mvpolyPolySuppDef) ≤ norm_integral_eq_of_measurable_lem (absDef_564 x) * (1 + w * MatrixLinearNs2280) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwl]) core_arithmetic_le_lem_1142
    linarith only [h2, h_step_hyp_16176, hδ1]
  have key := H h artinGaloisDef_1328 m0 hL p s x R _ hx hR h_le_hyp_14472
  set Λ := Real.log (2 * R * (1 + MatrixLinearNs2280) / δ) with h_step_hyp_38916
  set ℓ := Real.log (1 + w) with h_step_hyp_49992
  set l1 := Real.log (2 * R * (1 + w * MatrixLinearNs2280) / δ) with h_step_hyp_13686
  set sqrtNormIntegralDef := Real.log (2 * R * (1 + w * s.mvpolyPolySuppDef)) with h_step_hyp_25172
  have h_le_hyp_8364 : R ≤ R * (1 + MatrixLinearNs2280) := le_mul_of_one_le_right h_step_hyp_14068 (by linarith only [h_le_hyp_2202])
  have h_le_hyp_9230 : 2 ≤ 2 * R * (1 + MatrixLinearNs2280) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith only [h_le_hyp_8364, hδ1, hR]
  have h_le_hyp_6862 : 0 ≤ Λ := Real.log_nonneg (by linarith only [h_le_hyp_9230])
  have h_step_hyp_7750 : 0 ≤ ℓ := Real.log_nonneg (by linarith only [hw0])
  have h_le_hyp_4724 : ℓ ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hw0] : (0 : ℝ) < 1 + w)
    linarith only [this]
  have h_le_hyp_12394 : ℓ ^ 2 ≤ 4 * w := log_le_lem_1472 hw0.le
  have h_lt_hyp_2276 : 0 < 2 * R * (1 + w * MatrixLinearNs2280) := by nlinarith only [h_le_hyp_1358, hR]
  have val_fld_1682 : l1 ≤ Λ + ℓ := by
    rw [h_step_hyp_13686, h_step_hyp_38916, h_step_hyp_49992, ← Real.log_mul (by linarith only [h_le_hyp_9230]) (by linarith only [hw0])]
    apply Real.log_le_log (div_pos h_lt_hyp_2276 hδ)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    have : 0 ≤ 2 * R * (w + MatrixLinearNs2280) := mul_nonneg (by linarith only [hR]) (by linarith only [hw0, h_le_hyp_2202])
    nlinarith only [this]
  have h_step_hyp_11106 : 1 ≤ 2 * R * (1 + w * s.mvpolyPolySuppDef) := by
    have : 0 ≤ R * (w * s.mvpolyPolySuppDef) := mul_nonneg h_step_hyp_14068 h_le_hyp_5364
    nlinarith only [this, hR]
  have h_log_le_hyp_884 : 0 ≤ sqrtNormIntegralDef := Real.log_nonneg h_step_hyp_11106
  have h_log_lt_hyp_20 : sqrtNormIntegralDef ≤ l1 := by
    apply Real.log_le_log (by linarith only [h_step_hyp_11106])
    rw [le_div_iff₀ hδ]
    have h3 := mul_le_mul_of_nonneg_left hwl (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
    have h4 : 0 ≤ 2 * R * (1 + w * s.mvpolyPolySuppDef) * (1 - δ) :=
      mul_nonneg (by linarith only [h_step_hyp_11106]) (by linarith only [hδ1])
    nlinarith only [h3, h4]
  have h_le_hyp_4342 : sqrtNormIntegralDef ^ 2 ≤ 2 * Λ ^ 2 + 8 * w := by
    have h1 : sqrtNormIntegralDef ^ 2 ≤ (Λ + ℓ) ^ 2 := pow_le_pow_left₀ h_log_le_hyp_884 (h_log_lt_hyp_20.trans val_fld_1682) 2
    nlinarith only [h1, sq_nonneg (Λ - ℓ), h_le_hyp_12394]
  have h_eq_hyp_7758 : B ≤ max B 0 := le_max_left _ _
  have h_le_hyp_3636 : 0 ≤ max B 0 := le_max_right _ _
  set b := (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ x) s.IsConvexMeasureExistsPred2 with h_step_hyp_47810
  have h_le_hyp_12604 : 0 ≤ C₀ * artinGaloisDef_1328 * R := mul_nonneg (mul_nonneg hC₀.le h_step_hyp_40126) h_step_hyp_14068
  have h_mem_hyp_2608 : 0 ≤ max B 0 + R * Λ + 1 + 2 * C₀ * artinGaloisDef_1328 * R * Λ ^ 2 := by
    have h1 : 0 ≤ R * Λ := mul_nonneg h_step_hyp_14068 h_le_hyp_6862
    have h2 : 0 ≤ C₀ * artinGaloisDef_1328 * R * Λ ^ 2 := mul_nonneg h_le_hyp_12604 (sq_nonneg _)
    linarith only [h1, h2, h_le_hyp_3636]
  have hwb : w * b ≤ (max B 0 + R * Λ + 1 + 2 * C₀ * artinGaloisDef_1328 * R * Λ ^ 2) + w * (R + 8 * C₀ * artinGaloisDef_1328 * R) := by
    have e1 : R * l1 ≤ R * Λ + R * w := by
      have h1 : l1 ≤ Λ + w := by linarith only [val_fld_1682, h_le_hyp_4724]
      have h2 := mul_le_mul_of_nonneg_left h1 h_step_hyp_14068
      linarith only [h2, mul_add R Λ w]
    have e2 : C₀ * artinGaloisDef_1328 * R * sqrtNormIntegralDef ^ 2 ≤ C₀ * artinGaloisDef_1328 * R * (2 * Λ ^ 2 + 8 * w) :=
      mul_le_mul_of_nonneg_left h_le_hyp_4342 h_le_hyp_12604
    nlinarith only [key, e1, e2, h_eq_hyp_7758]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : b ≤ 2 * artinGaloisDef_1328 * (max B 0 + R * Λ + 1 + 2 * C₀ * artinGaloisDef_1328 * R * Λ ^ 2) + (R + 8 * C₀ * artinGaloisDef_1328 * R) := by
    have h1 := le_mul_of_one_le_left h_mem_hyp_2608 hwc
    have h2 : w * b ≤ w * (2 * artinGaloisDef_1328 * (max B 0 + R * Λ + 1 + 2 * C₀ * artinGaloisDef_1328 * R * Λ ^ 2) +
        (R + 8 * C₀ * artinGaloisDef_1328 * R)) := by nlinarith only [hwb, h1]
    exact le_of_mul_le_mul_left h2 hw0
  have h_ne_hyp_148 : 1 ≤ artinGaloisDef_1328 := by linarith only [prop_fld_2202]
  have polynomial_rings_lt_lem_106 : 1 ≤ max B 0 + 1 + Λ := by linarith only [h_le_hyp_3636, h_le_hyp_6862]
  exact abelian_heights_le_of_log_lem_6 hC₀ h_ne_hyp_148 hR h_le_hyp_3636 h_le_hyp_6862 polynomial_rings_lt_lem_106 supp_coeff_le_of_mvpoly_poly_lem_80

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3330
