module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532ConvexMeasure1304
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe286
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe604
public import Proofs.ConvexMeasure.ConvexMeasureNs1532ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogAbsNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem convex_measure_le_lem_1938 (P₁ P₂ P₃ P₄ : ℕ) : P₁ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₂ ≤ P₁ + P₂ + P₃ + P₄ ∧
    P₃ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₄ ≤ P₁ + P₂ + P₃ + P₄ := by omega

theorem convex_measure_le_lem_746 {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem convex_measure_le_lem_1822 {x u v a b : ℝ} (hx : 1 ≤ x) (hu : u ≤ x ^ a) (abs_sum_le_lem_246 : 0 ≤ v) (core_arithmetic_eq_lem_15176 : v ≤ x ^ 2)
    (hab : a + 2 ≤ b) : u * v ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc u * v ≤ x ^ a * x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact mul_le_mul hu core_arithmetic_eq_lem_15176 abs_sum_le_lem_246 (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 2) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x ^ b := convex_measure_le_lem_746 hx hab

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_7382 (hH : IsExpGaloisExistsPred) (hP : IsLogExpSqrtExistsPred) (hG : IsLogExistsPred10) (hC : IsConvexMeasureExistsPred36) : IsArtinGaloisExistsPred488 := by
  obtain ⟨h_step_hyp_48562, cp, hcp, hP1⟩ := hP
  obtain ⟨h_step_hyp_35916, C₃, val_fld_5610⟩ := hC
  obtain ⟨c₂, cG, h_lt_hyp_1280, val_fld_2938⟩ := convex_measure_exists_lem_90 hG (max C₃ 0)
  obtain ⟨c₂', h_computable_hyp_64, -, val_fld_4718⟩ := convex_measure_exists_lem_90 hG 1
  obtain ⟨c₄, h_le_hyp_14684⟩ := exp_abs_le_lem_4
  obtain ⟨h_step_hyp_53090, h_step_hyp_9322⟩ := convex_measure_prop_lem_156 hH
  obtain ⟨ce, hce⟩ : ∃ ce : ℕ, ce = h_step_hyp_48562 + h_step_hyp_35916 + cG + h_computable_hyp_64 + c₄ + h_step_hyp_53090 + 20 := ⟨_, rfl⟩
  obtain ⟨cS, h_step_hyp_58868, h_step_hyp_37808⟩ := h_step_hyp_9322 ce (by omega)
  intro β₀ hβ₀ h_step_hyp_11720
  obtain ⟨c₁, cr, CC, hc₁, h_step_hyp_41694, val_fld_1540⟩ := val_fld_5610 ce (by omega) β₀ cp hβ₀ h_step_hyp_11720 hcp
  obtain ⟨CP, hP2⟩ := hP1 ce (by omega) (4 * c₂) (4 * c₂ / Real.log 2) (cG + cS)
    (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  refine ⟨c₁, 2 * max (max CC 0 * (max CP 0 + 2) + 2) 0 + 2, hc₁, ?_⟩
  intro ϑ δ val_fld_2606 hδ A
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 6 * (⌈A⌉₊ + 1) := ⟨_, rfl⟩
  have h_le_hyp_4506 : 6 ≤ K := by omega
  have h_le_hyp_3700 : (6 : ℝ) ≤ K := by exact_mod_cast h_le_hyp_4506
  have hAK : A + 1 ≤ (K : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈A⌉₊ + 1 ≤ K)
    push_cast at h2
    linarith
  obtain ⟨A', h_step_hyp_55918, -, val_fld_1626⟩ := val_fld_1540 ϑ (K * max c₂' 0 / Real.log 2 + 1) (K * c₂') (h_computable_hyp_64 + cS) val_fld_2606
  obtain ⟨h_step_hyp_55926, -, h_eq_hyp_1636⟩ := hP2 ϑ (A' + 1) val_fld_2606
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ,
      h₀ = max (max h_step_hyp_55926 h_step_hyp_55918) (max ((K : ℝ) * ((cG + h_computable_hyp_64 : ℕ) : ℝ) + 1) (2 * A' + 60)) := ⟨_, rfl⟩
  have h_le_hyp_5004 : h_step_hyp_55926 ≤ h₀ := by rw [hh₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_le_hyp_8428 : h_step_hyp_55918 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_le_hyp_11904 : (K : ℝ) * ((cG + h_computable_hyp_64 : ℕ) : ℝ) + 1 ≤ h₀ := by
    rw [hh₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h_le_hyp_4966 : 2 * A' + 60 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have h_le_hyp_14662 : 1 ≤ h₀ := (le_add_of_nonneg_left (by positivity)).trans h_le_hyp_11904
  refine ⟨h₀, by linarith, ?_⟩
  intro a
  obtain ⟨a₁, h_step_hyp_16670, h_step_hyp_23492⟩ := h_eq_hyp_1636 a
  obtain ⟨artinGaloisDef_152, matrix_linear_eq_lem_13314⟩ : ∃ artinGaloisDef_152 : ℝ, artinGaloisDef_152 = max (max a a₁) (3 * K) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_8512, mvpoly_poly_coeff_le_lem_92, val_fld_4990⟩ := val_fld_1626 artinGaloisDef_152
  obtain ⟨a₄, h_eq_zero_hyp_52⟩ : ∃ a₄ : ℝ, a₄ = max h_step_hyp_8512 (3 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨AlgClosureLoc2, haM⟩ : ∃ AlgClosureLoc2 : ℝ, AlgClosureLoc2 = max a₁ h_step_hyp_8512 + 2 := ⟨_, rfl⟩
  have h_le_hyp_10772 : a ≤ artinGaloisDef_152 := by rw [matrix_linear_eq_lem_13314]; exact (le_max_left _ _).trans (le_max_left _ _)
  have h_le_hyp_5590 : a₁ ≤ artinGaloisDef_152 := by rw [matrix_linear_eq_lem_13314]; exact (le_max_right _ _).trans (le_max_left _ _)
  have h_step_hyp_34642 : 3 * (K : ℝ) ≤ artinGaloisDef_152 := by rw [matrix_linear_eq_lem_13314]; exact le_max_right _ _
  have h_le_hyp_8208 : h_step_hyp_8512 + 1 ≤ a₄ := by rw [h_eq_zero_hyp_52]; linarith [le_max_left h_step_hyp_8512 (3 * (K : ℝ))]
  have h_step_hyp_15216 : 3 * (K : ℝ) ≤ a₄ := by rw [h_eq_zero_hyp_52]; linarith [le_max_right h_step_hyp_8512 (3 * (K : ℝ))]
  have h_le_hyp_450 : a₁ + 2 ≤ AlgClosureLoc2 := by rw [haM]; linarith [le_max_left a₁ h_step_hyp_8512]
  have h_le_hyp_4452 : h_step_hyp_8512 + 2 ≤ AlgClosureLoc2 := by rw [haM]; linarith [le_max_right a₁ h_step_hyp_8512]
  obtain ⟨IsZmodLePred10, h_eq_hyp_6320⟩ : ∃ IsZmodLePred10 : ℕ, IsZmodLePred10 =
      h_step_hyp_58868 * (ce + (h_step_hyp_16670 + mvpoly_poly_coeff_le_lem_92 + c₄) + (cG + h_computable_hyp_64) + cS + K + ⌈a⌉₊ + ⌈AlgClosureLoc2⌉₊ + ⌈h₀⌉₊ + 1) +
        1000 * (⌈A'⌉₊ + ⌈artinGaloisDef_152⌉₊ + cG + cS + 20) + 1000 * (⌈a₄⌉₊ + h_computable_hyp_64 + cS + 3 * K + 20) +
        c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := ⟨_, rfl⟩
  obtain ⟨h_not_hyp_120, h_step_hyp_13252, h_step_hyp_40956, h_step_hyp_59428⟩ := h_eq_hyp_6320 ▸ convex_measure_le_lem_1938
    (h_step_hyp_58868 * (ce + (h_step_hyp_16670 + mvpoly_poly_coeff_le_lem_92 + c₄) + (cG + h_computable_hyp_64) + cS + K + ⌈a⌉₊ + ⌈AlgClosureLoc2⌉₊ + ⌈h₀⌉₊ + 1))
    (1000 * (⌈A'⌉₊ + ⌈artinGaloisDef_152⌉₊ + cG + cS + 20)) (1000 * (⌈a₄⌉₊ + h_computable_hyp_64 + cS + 3 * K + 20))
    (c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1))
  refine ⟨3 * a₄ + 10, IsZmodLePred10, ?_⟩
  intro B
  obtain ⟨x₁, hx₁⟩ := h_step_hyp_23492 B
  obtain ⟨x₂, hx₂⟩ := val_fld_4990 B
  obtain ⟨x₃, hx₃⟩ := h_step_hyp_37808 (h_step_hyp_16670 + mvpoly_poly_coeff_le_lem_92 + c₄) (cG + h_computable_hyp_64) K (by omega) ϑ h₀ a AlgClosureLoc2 val_fld_2606 h_le_hyp_11904 IsZmodLePred10 h_not_hyp_120 B
  obtain ⟨x₄, h_dvd_hyp_48⟩ := log_le_lem_286 C₃ c₂ cG cS val_fld_2938 CP ϑ A' artinGaloisDef_152 h₀ IsZmodLePred10 val_fld_2606 (by linarith) h_le_hyp_4966 h_step_hyp_13252 B
  obtain ⟨h_step_hyp_60208, h_le_hyp_248⟩ := log_le_lem_750 c₂ CP ϑ val_fld_2606
  obtain ⟨x₅, h_le_hyp_10946⟩ := log_le_lem_604 c₂' h_computable_hyp_64 cS val_fld_4718 ϑ A a₄ (2 * max CC 0) K IsZmodLePred10 val_fld_2606 h_le_hyp_4506 hAK h_step_hyp_15216 h_step_hyp_40956 B
  obtain ⟨x₆, h_le_hyp_2442⟩ := h_le_hyp_14684 A a₄ ce cS IsZmodLePred10 (by omega) h_step_hyp_59428 B
  obtain ⟨x₈, h_step_hyp_47644⟩ := log_le_lem_1454
  obtain ⟨x₇, h_step_hyp_2794⟩ := log_abs_ne_zero_lem_6 (max CC 0 * (max CP 0 + 2) + 2) δ ϑ β₀ B hδ val_fld_2606 hβ₀ h_step_hyp_11720
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max h_step_hyp_60208 x₅) (max x₆ (max x₇ (max x₈ 100)))), ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, h_le_hyp_7894⟩, ⟨h_step_hyp_10086, h_eq_hyp_2324⟩, h_le_hyp_4202, h_eq_hyp_9676, h_le_hyp_6580, h_le_hyp_1736⟩ := hx
  have h_step_hyp_8388 : (1 : ℝ) ≤ x := by linarith only [h_le_hyp_1736]
  have hx0 : (0 : ℝ) < x := by linarith only [h_le_hyp_1736]
  have h_step_hyp_15620 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, h_le_hyp_1736]
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have h_le_hyp_7742 : η ≤ 1 / 100 := by
    have h1 : x ^ (-h₀) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith only [h_le_hyp_14662])
    have h2 : x ^ (-1 : ℝ) ≤ 1 / 100 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_1736
    linarith only [hη₂, h1, h2]
  have h_padic_val_le_hyp_2 : (1 : ℝ) ≤ n := (Real.one_le_rpow h_step_hyp_8388 val_fld_2606.le).trans hn₁
  have hn1 : 1 ≤ n := by exact_mod_cast h_padic_val_le_hyp_2
  have hnx : (n : ℝ) ≤ x := hn₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by norm_num : (0.95 : ℝ) ≤ 1))
  have hn2 : (n : ℝ) + 1 ≤ x ^ 2 := by
    have : x + 1 ≤ x ^ 2 := by nlinarith only [h_le_hyp_1736]
    linarith only [this, hnx]
  have h_mem_hyp_338 : η ≤ x ^ (-h_step_hyp_55926) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith only [h_le_hyp_5004]))
  have h_mem_hyp_2474 : η ≤ x ^ (-h_step_hyp_55918) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith only [h_le_hyp_8428]))
  have h_step_hyp_56308 : x ^ (-artinGaloisDef_152) ≤ η := (Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith only [h_le_hyp_10772])).trans hη₁
  obtain ⟨m, Λ, h_step_hyp_48996, tensorLiouvilleDef_188, iN, f, G, e₀, abs_eq_lem_1044, hmn, h_eq_hyp_7034, hPl, hfm, hΛ, h_step_hyp_52654, h_step_hyp_54808, he₀, h_step_hyp_48220⟩ :=
    hx₁ x hx1 η hη₁ h_mem_hyp_338 n hn₁ hn₂
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ, G' = ⌈(K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x⌉₊ := ⟨_, rfl⟩
  have abs_sum_le_lem_246 : 0 ≤ (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (Real.log_nonneg (by norm_num))) (by linarith only [h_step_hyp_15620])
  have h_log_le_hyp_396 : (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x ≤ G' := by rw [hG']; exact Nat.le_ceil _
  have h_log_le_hyp_698 : (G' : ℝ) ≤ ((K : ℝ) * max c₂' 0 / Real.log 2 + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one abs_sum_le_lem_246
    rw [hG']; linarith only [this, h_step_hyp_15620]
  have h_card_le_hyp_426 : (Fintype.card Λ : ℝ) ≤ x ^ artinGaloisDef_152 := hΛ.trans (Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 h_le_hyp_5590)
  have absDef_164 := h_le_hyp_248 x h_step_hyp_10086 n hn₁ hn₂ m G e₀ hmn h_step_hyp_54808 he₀
  obtain ⟨side, hs1, det_eq_lem_132, r, N, M', g, k₀, h_step_hyp_3376, h_step_hyp_3618, hrn, hN, hM', hNM, hgr, h_nat_deg_le_hyp_114, hk₀, h_step_hyp_20524, h_step_hyp_46626, h_sum_hyp_258,
    h_ne_zero_hyp_1798, h_log_le_hyp_870⟩ := hx₂ x hx2 η h_step_hyp_56308 h_mem_hyp_2474 n hn₁ hn₂ m Λ f e₀ G G' abs_eq_lem_1044 hmn h_card_le_hyp_426 h_eq_hyp_7034 hPl hfm absDef_164 h_log_le_hyp_698
  have hr1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_step_hyp_41694 (by linarith only [h_padic_val_le_hyp_2])) h_step_hyp_3618
    have h_deriv_hyp_28 : 0 < r := by exact_mod_cast h0
    omega
  have h_le_hyp_11498 : (h_step_hyp_3376 : ℝ) ≤ x ^ 2 := by
    have h1 : (h_step_hyp_3376 : ℝ) ≤ ((h_step_hyp_3376 + (G' + 1) * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith only [h1, h_ne_zero_hyp_1798, h_step_hyp_47644 x h_le_hyp_6580 n hn₂]
  have h_step_hyp_14074 := sum_mem_lem_430 β₀ η n r N g k₀ hrn hgr h_step_hyp_46626
  have h_le_hyp_3972 : ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ :=
    hNM.trans (Real.rpow_le_rpow_of_exponent_le h_step_hyp_8388 (by linarith only [h_le_hyp_8208]))
  refine ⟨N, M', fun t k => g t (k + k₀), hN, hM', ?_, h_step_hyp_14074.1, by rw [h_step_hyp_14074.2]; exact h_sum_hyp_258, ?_⟩
  · have h1 : ((N * n * M' : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * n := by push_cast; ring
    rw [h1]
    exact convex_measure_le_lem_1822 h_step_hyp_8388 hNM (Nat.cast_nonneg _) (by linarith only  [hn2])
      (by linarith only [h_le_hyp_8208, h_step_hyp_15216, h_le_hyp_3700])
  · intro q _ polynomial_rings_eq_lem_774 norm_le_lem_540 w sc h hS J
    obtain ⟨sc', hn', hT', hY', matrix_linear_eq_zero_lem_1192, h_step_hyp_56632, hSE, h_step_hyp_16180, h_eq_hyp_1020, hTY, h_step_hyp_56102, h_le_hyp_8786, hSup, h_step_hyp_58720⟩ :=
      hx₃ x hx3 η hη₁ hη₂ n hn₁ hn₂ w sc h hS k₀ hk₀ h_step_hyp_20524
    have h_le_hyp_15124 : x ^ IsZmodLePred10 ≤ sc'.T := by rw [hT']; exact h_step_hyp_16180
    have h_log_lt_hyp_54 : 0 < Real.log sc'.Y := by rw [hY']; exact h_eq_hyp_1020
    have h_log_le_hyp_134 : Real.log sc'.T ≤ Real.log sc'.Y := by rw [hT', hY']; exact hTY
    have hYB' : Real.log sc'.Y ≤ B * Real.log x := by rw [hY']; exact h_step_hyp_56102
    obtain ⟨h_step_hyp_39068, h_step_hyp_40966⟩ := h_step_hyp_48220 w sc' (h * Real.exp (-(k₀ * η))) (hSE h_step_hyp_16670 (by omega)) hn'
    have h_le_hyp_8176 : (n : ℝ) ^ 4 ≤ x ^ K :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 4).trans (pow_le_pow_right₀ h_step_hyp_8388 (by omega))
    have h_le_hyp_6798 : ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) ≤ x ^ AlgClosureLoc2 := by
      push_cast
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact convex_measure_le_lem_1822 h_step_hyp_8388 hΛ (by positivity) (by linarith only [hm, hn2]) (by linarith only [h_le_hyp_450])
    have h_eq_hyp_2466 := h_le_hyp_8786 cG (by omega) _ le_rfl h_le_hyp_8176 _ h_le_hyp_6798
    obtain ⟨E₁, ρ₁, h_step_hyp_28310, ε₁, U₁, δ₁, h_le_hyp_5676, h_step_hyp_62982, h_step_hyp_14962, h_le_hyp_12318, hU₁, hε₁, ho₁, hδ₁, h_step_hyp_58740⟩ :=
      h_dvd_hyp_48 x h_le_hyp_7894 η h_lt_hyp_1032 hη₂ n hn₁ hn₂ w sc' _ hn' h_le_hyp_15124 h_log_lt_hyp_54 h_log_le_hyp_134 hYB' hSup m Λ f G e₀ side hmn h_eq_hyp_7034 hfm h_card_le_hyp_426
        h_step_hyp_52654 h_step_hyp_54808 he₀ h_step_hyp_39068 hs1 det_eq_lem_132 h_eq_hyp_2466 h_step_hyp_40966
    obtain ⟨h_step_hyp_52648, h_step_hyp_37392⟩ := h_log_le_hyp_870 w sc' (h * Real.exp (-(k₀ * η))) E₁ ρ₁ h_step_hyp_28310 ε₁
      (3 * sc'.n * Real.log sc'.Y) U₁ δ₁ (hSE mvpoly_poly_coeff_le_lem_92 (by omega)) hn'
    obtain ⟨S₂⟩ := h_step_hyp_37392 h_le_hyp_5676 h_step_hyp_14962 h_le_hyp_12318 rfl hU₁ hε₁ ho₁ hδ₁ h_step_hyp_58740
    have hL : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (Real.log_nonneg h_padic_val_le_hyp_2)
    have h_le_hyp_7520 : 0 ≤ max CC 0 := le_max_right _ _
    have h_le_hyp_7620 : 0 ≤ max CP 0 := le_max_right _ _
    have hS0 : 0 ≤ E₁ + n ^ 2 * Real.log n := by linarith only [h_le_hyp_5676, hL]
    have h_card_le_hyp_258 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith only [h_padic_val_le_hyp_2])).trans (by linarith only [])
    have h_le_hyp_7124 : (n : ℝ) ^ 2 * Real.log n ≤ n ^ 3 := by
      have := mul_le_mul_of_nonneg_left h_card_le_hyp_258 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      calc (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * n := this
        _ = (n : ℝ) ^ 3 := by ring
    have h_closed_hyp_24 : CC * (E₁ + n ^ 2 * Real.log n) ≤ 2 * max CC 0 * n ^ 3 :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * (2 * n ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [h_step_hyp_14962, h_le_hyp_7124]) h_le_hyp_7520
        _ = 2 * max CC 0 * n ^ 3 := by ring
    have h_step_hyp_8770 : ((Fintype.card (Fin N × Fin M') * (r + 1) : ℕ) : ℝ) ≤ x ^ AlgClosureLoc2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h1 : ((N * M' * (r + 1) : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by push_cast; ring
      rw [h1]
      exact convex_measure_le_lem_1822 h_step_hyp_8388 hNM (by positivity) (by linarith only [hr, hn2]) (by linarith only [h_le_hyp_4452])
    have h_eq_hyp_8122 := h_le_hyp_8786 h_computable_hyp_64 (by omega) _ h_le_hyp_8176 le_rfl _ h_step_hyp_8770
    obtain ⟨artinGaloisDef_162, E, ρ, o, ε, h_step_hyp_13998, h_step_hyp_38894, h_step_hyp_4904, val_fld_2826, h_le_hyp_14786, h_lt_hyp_894, h_supp_subset_hyp_14, h_le_hyp_1724, h_le_hyp_14604, hε0, h_sum_le_hyp_16, ⟨S₃⟩⟩ :=
      h_le_hyp_10946 x h_eq_hyp_2324 η h_lt_hyp_1032 n hn₁ hn₂ w sc' _ hn' h_le_hyp_15124 h_log_lt_hyp_54 h_log_le_hyp_134 hYB' hSup q polynomial_rings_eq_lem_774 norm_le_lem_540 r N M' g h_step_hyp_3376 G' _ hrn hN hM'
        h_nat_deg_le_hyp_114 hgr h_le_hyp_3972 h_ne_zero_hyp_1798 h_log_le_hyp_396 h_step_hyp_52648 h_closed_hyp_24 h_eq_hyp_8122 S₂
    have h_le_hyp_2846 : 1 ≤ IsZmodLePred10 := by omega
    have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := by
      have := pow_le_pow_right₀ h_step_hyp_8388 h_le_hyp_2846
      rw [pow_one] at this; linarith only [this, hS.artin_galois_le_lem_1846, h_le_hyp_1736]
    have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le (pow_pos (by linarith only [h_le_hyp_13692]) _) hS.prop_fld_1688
    have h_eq_hyp_1694 := h_le_hyp_2442 x h_le_hyp_4202 η h_lt_hyp_1032 h_le_hyp_7742 n hn1 hn₂ w sc sc' h k₀ hS hk₀ h_step_hyp_20524 hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_56632
      (hSE c₄ (by omega)) hSup h_step_hyp_58720 q polynomial_rings_eq_lem_774 norm_le_lem_540 r N M' g h_step_hyp_3376 artinGaloisDef_162 h_computable_hyp_64 E ρ o ε _ _ hr1 hrn hN hM' h_le_hyp_11498 h_le_hyp_3972 h_nat_deg_le_hyp_114
      hgr (by rw [← hT']; exact h_step_hyp_52648) (by rw [← hT']; exact h_step_hyp_13998) (by rw [← hT']; exact h_step_hyp_38894) h_step_hyp_4904 h_le_hyp_14786 h_lt_hyp_894 h_supp_subset_hyp_14 h_le_hyp_1724
      (by rw [← hT']; exact h_le_hyp_14604) hε0 h_sum_le_hyp_16 le_rfl le_rfl S₃ J
    have h_eq_hyp_322 : CC * (E₁ + n ^ 2 * Real.log n) ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [h_step_hyp_62982]) h_le_hyp_7520
    have h_step_hyp_62116 : max (CC * (E₁ + n ^ 2 * Real.log n)) 0 ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      max_le h_eq_hyp_322 (mul_nonneg h_le_hyp_7520 (add_nonneg (mul_nonneg (by linarith only [h_le_hyp_7620]) hL) zero_le_one))
    have h_step_hyp_9670 : E ≤ (max CC 0 * (max CP 0 + 2) + 2) * n ^ 2 * Real.log n + (max CC 0 * (max CP 0 + 2) + 2) := by
      linarith only [val_fld_2826, h_step_hyp_62116, mul_nonneg h_le_hyp_7520 hL, mul_nonneg h_le_hyp_7520 h_le_hyp_7620, hL, h_le_hyp_7520]
    have hnum := h_step_hyp_2794 x h_eq_hyp_9676 η h_lt_hyp_1032 h_le_hyp_7742 n hn₁ hn₂ sc.T h q r N M' g k₀ h_step_hyp_3376 artinGaloisDef_162 E h_le_hyp_13692 (hTY.trans h_step_hyp_56102) infPlaceFinPlaceDiscrDef
      hk₀ h_step_hyp_20524 hrn hN hM' hgr h_step_hyp_46626 polynomial_rings_eq_lem_774 (by rw [← hT']; exact h_step_hyp_38894) h_step_hyp_9670
    exact fun X hX => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (h_eq_hyp_1694 X hX) le_rfl hnum le_rfl

end ArtinDedekindLSeries.ConvexMeasureNs1532
