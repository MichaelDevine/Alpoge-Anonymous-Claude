module

public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs982

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem core_arithmetic_eq_lem_13808 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.CoreArithmeticNs198 Y ζ) (hζ : ζ ≤ ζ') : ω.CoreArithmeticNs198 Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)

theorem core_arithmetic_le_lem_3664 {c c' : ℕ} (hc : 2 * c' + 10 ≤ c) {Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ}
    (hE : ConvexMeasureNs1330 c Θ sc h η M) {t : ℝ≥0} (ht : sc.T ^ c ≤ (t : ℝ)) (h_step_hyp_7972 : (t : ℝ) ≤ h) :
    ConvexMeasureNs1330 c' Θ sc h η M ∧ sc.T ^ c' ≤ (t : ℝ) ∧ ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ ∧
      sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ^ 10 ≤ (t : ℝ) ∧ 1 ≤ t := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hcc : c' ≤ c := by omega
  have h_step_hyp_48100 : 10 ≤ c := by omega
  have h_mem_hyp_1064 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hcc
  have h_step_hyp_45072 : 1 ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : 1 ≤ h := h_step_hyp_45072.trans hE.polynomial_rings_le_lem_1844
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have val_fld_2938 : 1 ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have hΘ : 1 ≤ Θ := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      have h_le_hyp_5804 : (3 : ℝ) ≤ sc.T :=
        le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT
      exact le_of_lt (lt_of_lt_of_le (he.trans (by norm_num)) h_le_hyp_5804)
    have diff_on_diff_exists_lem_8 : (1 : ℝ) ≤ Real.log sc.T :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
    exact diff_on_diff_exists_lem_8.trans hE.log_le_lem_1572
  have h_le_hyp_3670 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_mem_hyp_1064
  have hcR : -(c : ℝ) ≤ -(c' : ℝ) := by
    have : (c' : ℝ) ≤ c := by exact_mod_cast hcc
    linarith
  have h_le_hyp_8786 : ConvexMeasureNs1330 c' Θ sc h η M :=
    { polynomial_rings_exists_lem_300 := hE.polynomial_rings_exists_lem_300
      tot_deg_le_lem_36 := hE.tot_deg_le_lem_36.trans h_le_hyp_3670
      prop_fld_1580 := hE.prop_fld_1580
      convex_measure_le_lem_1784 := (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans hE.convex_measure_le_lem_1784
      prop_fld_1558 := (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans hE.prop_fld_1558
      prop_fld_1294 := hE.prop_fld_1294
      thin := core_arithmetic_eq_lem_13808 hE.thin h_le_hyp_3670
      artin_galois_le_lem_1012 := hE.artin_galois_le_lem_1012
      prop_fld_2206 := (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans hE.prop_fld_2206
      prop_fld_1010 := (pow_le_pow_right₀ hΘ hcc).trans hE.prop_fld_1010
      polynomial_rings_le_lem_1844 := h_mem_hyp_1064.trans hE.polynomial_rings_le_lem_1844
      prop_fld_500 := hE.prop_fld_500
      val_fld_6058 := hE.val_fld_6058
      prop_fld_1322 := hE.prop_fld_1322.trans (Real.rpow_le_rpow_of_exponent_le hΘ hcR)
      log_le_lem_1572 := hE.log_le_lem_1572
      log_le_fld_64 := hE.log_le_fld_64
      log_le_fld_74 := hE.log_le_fld_74
      prop_fld_2004 := hE.prop_fld_2004
      prop_fld_1654 := (pow_le_pow_right₀ val_fld_2938 hcc).trans hE.prop_fld_1654 }
  refine ⟨h_le_hyp_8786, h_mem_hyp_1064.trans ht, ?_, hE.tot_deg_le_lem_36.trans h_le_hyp_3670, (pow_le_pow_right₀ val_fld_5822 h_step_hyp_48100).trans ht, ?_⟩
  · have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have val_fld_2864 : (0 : ℝ) ≤ sc.T := zero_le_one.trans val_fld_5822
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ sc.G := zero_le_one.trans val_fld_2938
    have hm1 : 1 ≤ max (h * sc.T) sc.G := h_mem_hyp_2814.trans (le_max_left _ _)
    have mvpoly_poly_tot_deg_le_lem_206 : (t : ℝ) * sc.G * sc.T ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
      calc (t : ℝ) * sc.G * sc.T = ((t : ℝ) * sc.T) * sc.G := by ring
        _ ≤ (h * sc.T) * sc.G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_7972 val_fld_2864) h_ne_zero_hyp_1506
        _ ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) h_ne_zero_hyp_1506 (zero_le_one.trans hm1)
    have deriv_coeff_nat_deg_le_lem_6 : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ max (h * sc.T) sc.G ^ c :=
      calc ((t : ℝ) * sc.G * sc.T) ^ c'
          ≤ (max (h * sc.T) sc.G * max (h * sc.T) sc.G) ^ c' :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg matrix_linear_exists_lem_1318 h_ne_zero_hyp_1506) val_fld_2864) mvpoly_poly_tot_deg_le_lem_206 c'
        _ = max (h * sc.T) sc.G ^ (2 * c') := by rw [← sq, ← pow_mul]
        _ ≤ max (h * sc.T) sc.G ^ c := pow_le_pow_right₀ hm1 (by omega)
    refine deriv_coeff_nat_deg_le_lem_6.trans ?_
    rcases max_cases (h * sc.T) sc.G with ⟨h_step_hyp_62116, _⟩ | ⟨h_step_hyp_62116, _⟩
    · rw [h_step_hyp_62116]; exact hE.prop_fld_1558
    · rw [h_step_hyp_62116]; exact hE.prop_fld_1654
  · have h1t : (1 : ℝ) ≤ t := h_step_hyp_45072.trans ht
    exact_mod_cast h1t

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs982
