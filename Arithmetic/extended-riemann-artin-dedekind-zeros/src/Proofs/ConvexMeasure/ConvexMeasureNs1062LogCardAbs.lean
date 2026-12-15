module

public import Proofs.ComplexAnalytic.ArtinDedekindLSeriesComplexAnalytic142
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesNormLe286
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSumProdEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1450ConvexMeasureDiff
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs1062

open Complex MeasureTheory
open Filter Topology

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def IsLogCardAbsLePred (D : ConvexMeasureNs50 sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexAnalyticDef_84 ξ h s +
    dslope (fun z => complexAnalyticDef_84 ξ h z - complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)

theorem log_abs_le_lem_102 (y : ℝ) : Real.log (2 + |y|) ≤ 4 * √(1 + |y|) := by
  have hy0 := abs_nonneg y
  have e : (2 : ℝ) + |y| = 1 + (1 + |y|) := by ring
  rw [e]
  have h1 := Real.log_sqrt (show (0 : ℝ) ≤ 1 + (1 + |y|) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (1 + |y|) by positivity))
  have h3 : √(1 + (1 + |y|)) ≤ 2 * √(1 + |y|) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  linarith

theorem norm_abs_le_lem_132 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (h0 : 3 / 5 ≤ s.re)
    (h1 : s.re ≤ 2) :
    ‖complexAnalyticDef_84 ξ h s‖ ≤ 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
  have hy0 := abs_nonneg s.im
  have h_step_hyp_39132 := hh.ne'
  have hsn : 3 / 10 * (1 + |s.im|) ≤ ‖s‖ := by
    have a1 := Complex.re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    linarith
  have h_le_hyp_15174 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at a1
    rw [Complex.add_im, Complex.one_im, add_zero] at a2
    linarith
  have hb := norm_le_lem_286 hξ hh (s := s) (by linarith)
  have prop_fld_1538 : 0 ≤ (1 + ξ + h) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hP : (ξ + h) ^ (s.re + 1) ≤ (1 + ξ + h) ^ (3 : ℝ) :=
    le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have mvpoly_poly_tot_deg_le_lem_206 : 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) ≤ ‖s‖ * ‖s + 1‖ :=
    mul_le_mul hsn h_le_hyp_15174 (by positivity) (norm_nonneg _)
  have hden : h * (3 / 20 * (1 + |s.im|) ^ 2) ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have e : 3 / 20 * (1 + |s.im|) ^ 2 = 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) := by ring
    rw [e]
    exact mvpoly_poly_tot_deg_le_lem_206
  have h_ne_zero_hyp_1164 : 0 < h * (3 / 20 * (1 + |s.im|) ^ 2) := mul_pos hh (by positivity)
  calc ‖complexAnalyticDef_84 ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := hb
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (norm_nonneg _))
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * (3 / 20 * (1 + |s.im|) ^ 2)) :=
        div_le_div_of_nonneg_left (by linarith) h_ne_zero_hyp_1164 hden
    _ = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
        field_simp <;> ring

theorem diff_on_diff_abs_lt_lem {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    DifferentiableOn ℂ (dslope (fun z => complexAnalyticDef_84 ξ h z - complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) 1)
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_dslope
    (hU.mem_nhds (by show (0 : ℝ) < (1 : ℂ).re; norm_num))).2 ?_
  intro z hz
  have hz' : 0 < z.re := hz
  have matrix_linear_eq_lem_13028 : z + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (complexAnalyticDef_84 ξ h) z := diff_prop_lem_16 hξ hh hz'
  have h2 : DifferentiableAt ℂ (fun z : ℂ => complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) z := by
    fun_prop (disch := exact matrix_linear_eq_lem_13028)
  exact (h1.sub h2).differentiableWithinAt

theorem norm_abs_le_lem_6 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) : ∃ combinatoricsGraphDef_198 : ℝ, 0 ≤ combinatoricsGraphDef_198 ∧
    ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖dslope (fun z => complexAnalyticDef_84 ξ h z - complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) 1 s‖ ≤
        combinatoricsGraphDef_198 / (1 + |s.im|) ^ 2 := by
  have hd := diff_on_diff_abs_lt_lem hξ hh
  have h_step_hyp_62646 : (Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    show 0 < z.re
    linarith [hz.1.1]
  obtain ⟨abelianHeightsDef_240, h_ne_zero_hyp_806⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.mono h_step_hyp_62646)
  obtain ⟨WittSubspaceNs754, h_step_hyp_13734⟩ : ∃ WittSubspaceNs754 : ℝ, WittSubspaceNs754 = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  have h_le_hyp_14688 : 0 ≤ WittSubspaceNs754 := by
    rw [h_step_hyp_13734]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨t1, core_arithmetic_eq_lem_1284⟩ : ∃ t1 : ℝ, t1 = ‖complexAnalyticDef_84 ξ h 1‖ := ⟨_, rfl⟩
  have h_le_hyp_1836 : 0 ≤ t1 := by rw [core_arithmetic_eq_lem_1284]; exact norm_nonneg _
  have h_le_hyp_1032 := abs_nonneg abelianHeightsDef_240
  refine ⟨9 * |abelianHeightsDef_240| + 3 / 2 * (WittSubspaceNs754 + 4 * t1), by positivity, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases hy2 : |s.im| ≤ 2
  · have hmem : s ∈ Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h0, h1⟩, abs_le.1 hy2⟩
    have hb := h_ne_zero_hyp_806 s hmem
    have h_le_hyp_11710 : (1 + |s.im|) ^ 2 ≤ 9 := by nlinarith
    have h_eq_hyp_32 : |abelianHeightsDef_240| ≤ 9 * |abelianHeightsDef_240| / (1 + |s.im|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_11710 h_le_hyp_1032]
    calc _ ≤ |abelianHeightsDef_240| := hb.trans (le_abs_self _)
      _ ≤ 9 * |abelianHeightsDef_240| / (1 + |s.im|) ^ 2 := h_eq_hyp_32
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push_neg at hy2
    have hs1 : s ≠ 1 := by
      intro e
      rw [e, Complex.one_im, abs_zero] at hy2
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field]
    beta_reduce
    have hg1 : complexAnalyticDef_84 ξ h 1 - complexAnalyticDef_84 ξ h 1 * (2 / ((1 : ℂ) + 1)) = 0 := by norm_num
    rw [hg1, sub_zero, norm_div]
    have hn2 : ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / (1 + |s.im|) := by
      have h_le_hyp_15174 : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
        have a1 := Complex.re_le_norm (s + 1)
        have a2 := Complex.abs_im_le_norm (s + 1)
        rw [Complex.add_re, Complex.one_re] at a1
        rw [Complex.add_im, Complex.one_im, add_zero] at a2
        linarith
      rw [norm_div]
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e2]
      calc 2 / ‖s + 1‖ ≤ 2 / ((1 + |s.im|) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h_le_hyp_15174
        _ = 4 / (1 + |s.im|) := by field_simp <;> ring
    have htm : ‖complexAnalyticDef_84 ξ h s‖ ≤ WittSubspaceNs754 / (1 + |s.im|) := by
      refine (norm_abs_le_lem_132 hξ hh h0 h1).trans ?_
      rw [← h_step_hyp_13734]
      exact div_le_div_of_nonneg_left h_le_hyp_14688 hu0 (le_self_pow₀ (by linarith) (by norm_num))
    have hgs : ‖complexAnalyticDef_84 ξ h s - complexAnalyticDef_84 ξ h 1 * (2 / (s + 1))‖ ≤ (WittSubspaceNs754 + 4 * t1) / (1 + |s.im|) := by
      calc ‖complexAnalyticDef_84 ξ h s - complexAnalyticDef_84 ξ h 1 * (2 / (s + 1))‖
          ≤ ‖complexAnalyticDef_84 ξ h s‖ + ‖complexAnalyticDef_84 ξ h 1 * (2 / (s + 1))‖ := norm_sub_le _ _
        _ ≤ WittSubspaceNs754 / (1 + |s.im|) + t1 * (4 / (1 + |s.im|)) := by
            rw [norm_mul, ← core_arithmetic_eq_lem_1284]
            exact add_le_add htm (mul_le_mul_of_nonneg_left hn2 h_le_hyp_1836)
        _ = (WittSubspaceNs754 + 4 * t1) / (1 + |s.im|) := by ring
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : 2 / 3 * (1 + |s.im|) ≤ ‖s - 1‖ := by
      have a2 := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at a2
      linarith
    have polynomial_rings_eq_lem_1442 : 0 ≤ (WittSubspaceNs754 + 4 * t1) / (1 + |s.im|) := div_nonneg (by linarith) hu0.le
    calc ‖complexAnalyticDef_84 ξ h s - complexAnalyticDef_84 ξ h 1 * (2 / (s + 1))‖ / ‖s - 1‖
        ≤ ((WittSubspaceNs754 + 4 * t1) / (1 + |s.im|)) / (2 / 3 * (1 + |s.im|)) :=
          (div_le_div_of_nonneg_right hgs (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left polynomial_rings_eq_lem_1442 (by positivity) polynomial_rings_eq_of_mvpoly_poly_lem_560)
      _ = 3 / 2 * (WittSubspaceNs754 + 4 * t1) / (1 + |s.im|) ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem diff_prop_lem_22 (D : ConvexMeasureNs50 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (IsLogCardAbsLePred D σ ξ h) z := by
  have h_step_hyp_21172 : 0 < z.re := by linarith
  have h_diff_hyp_84 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
    intro k
    have coeff_ne_zero_of_val_lem : D.fn k z ≠ 0 := D.prop_fld_1352 k z hz
    exact (((D.poly_nat_deg_le_of_diff_norm_lem k).analyticAt z).deriv.differentiableAt).div ((D.poly_nat_deg_le_of_diff_norm_lem k) z) coeff_ne_zero_of_val_lem
  have h_step_hyp_18114 : DifferentiableAt ℂ (complexAnalyticDef_84 ξ h) z := diff_prop_lem_16 hξ hh h_step_hyp_21172
  have h_norm_lt_hyp_44 := (diff_on_diff_abs_lt_lem hξ hh).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {z : ℂ | 0 < z.re} from h_step_hyp_21172))
  show DifferentiableAt ℂ (fun s => -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexAnalyticDef_84 ξ h s +
    dslope (fun z => complexAnalyticDef_84 ξ h z - complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)) z
  fun_prop

theorem norm_abs_le_lem_130 (D : ConvexMeasureNs50 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖IsLogCardAbsLePred D σ ξ h s‖ ≤ K * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨CoreArithmeticNs2082, -, val_fld_4704⟩ := D.artin_galois_prop_of_galois_matrix_lem
  obtain ⟨combinatoricsGraphDef_198, h_step_hyp_718, h_step_hyp_15468⟩ := norm_abs_le_lem_6 hξ hh
  obtain ⟨WittSubspaceNs754, h_step_hyp_13734⟩ : ∃ WittSubspaceNs754 : ℝ, WittSubspaceNs754 = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs966, h_compact_hyp_6⟩ : ∃ CoreArithmeticNs966 : ℝ, CoreArithmeticNs966 = ∑ k, ‖D.coef σ k‖ := ⟨_, rfl⟩
  have h_le_hyp_12582 : 0 ≤ CoreArithmeticNs966 := by rw [h_compact_hyp_6]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨CoreArithmeticNs966 * 40 * |CoreArithmeticNs2082| * WittSubspaceNs754 + combinatoricsGraphDef_198, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith)
  have diff_on_diff_exists_lem_8 := log_abs_le_lem_102 s.im
  have h_diff_hyp_84 : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |CoreArithmeticNs2082| * √(1 + |s.im|) := by
    intro k
    have hk := val_fld_4704 k (1 / 10) s (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e : CoreArithmeticNs2082 * Real.log (2 + |s.im|) / (1 / 10) = 10 * (CoreArithmeticNs2082 * Real.log (2 + |s.im|)) := by ring
    rw [e] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self CoreArithmeticNs2082)) h_log_le_hyp_998,
      mul_nonneg (abs_nonneg CoreArithmeticNs2082) (sub_nonneg.2 diff_on_diff_exists_lem_8)]
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ CoreArithmeticNs966 * (40 * |CoreArithmeticNs2082| * √(1 + |s.im|)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [h_compact_hyp_6, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h_diff_hyp_84 k) (norm_nonneg _)
  have htm : ‖complexAnalyticDef_84 ξ h s‖ ≤ WittSubspaceNs754 / (1 + |s.im|) ^ 2 := by
    rw [h_step_hyp_13734]
    exact norm_abs_le_lem_132 hξ hh h0 h1
  have h_le_hyp_7684 : ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexAnalyticDef_84 ξ h s‖ ≤
      CoreArithmeticNs966 * 40 * |CoreArithmeticNs2082| * WittSubspaceNs754 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [norm_mul, norm_neg]
    calc _ ≤ CoreArithmeticNs966 * (40 * |CoreArithmeticNs2082| * √(1 + |s.im|)) * (WittSubspaceNs754 / (1 + |s.im|) ^ 2) :=
          mul_le_mul hsum htm (norm_nonneg _) (mul_nonneg h_le_hyp_12582 (by positivity))
      _ = _ := by ring
  have hcard : ‖dslope (fun z => complexAnalyticDef_84 ξ h z - complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) 1 s /
      (Fintype.card G : ℂ)‖ ≤ ‖dslope (fun z => complexAnalyticDef_84 ξ h z - complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) 1 s‖ := by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa using h1
  have h_step_hyp_57098 : 1 ≤ √(1 + |s.im|) := Real.one_le_sqrt.2 (by linarith)
  have h_step_hyp_49456 : √(1 + |s.im|) / (1 + |s.im|) ^ 2 = (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have h_step_hyp_58552 : combinatoricsGraphDef_198 / (1 + |s.im|) ^ 2 ≤ combinatoricsGraphDef_198 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right h_step_hyp_718 h_step_hyp_57098) (by positivity)
  calc ‖IsLogCardAbsLePred D σ ξ h s‖
      ≤ ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * complexAnalyticDef_84 ξ h s‖ +
          ‖dslope (fun z => complexAnalyticDef_84 ξ h z - complexAnalyticDef_84 ξ h 1 * (2 / (z + 1))) 1 s /
            (Fintype.card G : ℂ)‖ := norm_add_le _ _
    _ ≤ CoreArithmeticNs966 * 40 * |CoreArithmeticNs2082| * WittSubspaceNs754 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) + combinatoricsGraphDef_198 / (1 + |s.im|) ^ 2 :=
        add_le_add h_le_hyp_7684 (hcard.trans (h_step_hyp_15468 s h0 h1))
    _ ≤ (CoreArithmeticNs966 * 40 * |CoreArithmeticNs2082| * WittSubspaceNs754 + combinatoricsGraphDef_198) * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
        rw [add_mul]
        linarith
    _ = (CoreArithmeticNs966 * 40 * |CoreArithmeticNs2082| * WittSubspaceNs754 + combinatoricsGraphDef_198) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by rw [h_step_hyp_49456]

theorem convex_measure_prop_of_integrable_integral_lem (D : ConvexMeasureNs50 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable (fun t : ℝ => IsLogCardAbsLePred D σ ξ h (2 + t * I)) ∧
    Integrable (fun t : ℝ => IsLogCardAbsLePred D σ ξ h (3 / 5 + t * I)) ∧
    ∫ t : ℝ, IsLogCardAbsLePred D σ ξ h (2 + t * I) = ∫ t : ℝ, IsLogCardAbsLePred D σ ξ h (3 / 5 + t * I) := by
  obtain ⟨K, hK⟩ := norm_abs_le_lem_130 D σ hξ hh
  have hf : ∀ z : ℂ, 3 / 5 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ (IsLogCardAbsLePred D σ ξ h) z :=
    fun z h0 _ => diff_prop_lem_22 D σ hξ hh (by linarith)
  have h_step_hyp_45490 : ∀ x y : ℝ, 3 / 5 ≤ x → x ≤ 2 →
      ‖IsLogCardAbsLePred D σ ξ h (x + y * I)‖ ≤ K * (1 + |y|) ^ (-(3 / 2 : ℝ)) := by
    intro x y hx0 hx1
    have core_arithmetic_eq_of_has_deriv_lem_2 : ((x : ℂ) + y * I).re = x := by simp
    have core_arithmetic_eq_of_has_deriv_lem : ((x : ℂ) + y * I).im = y := by simp
    have hb := hK ((x : ℂ) + y * I) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; exact hx0) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; exact hx1)
    rwa [core_arithmetic_eq_of_has_deriv_lem] at hb
  have hcont : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Continuous fun t : ℝ => IsLogCardAbsLePred D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    refine continuous_iff_continuousAt.2 fun t => ?_
    have core_arithmetic_eq_of_has_deriv_lem_2 : ((x : ℂ) + t * I).re = x := by simp
    have hz := hf ((x : ℂ) + t * I) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; exact hx0) (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; exact hx1)
    exact ContinuousAt.comp (g := IsLogCardAbsLePred D σ ξ h) hz.continuousAt (by fun_prop)
  have hint : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Integrable fun t : ℝ => IsLogCardAbsLePred D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
    refine Integrable.mono' (hI.const_mul K) (hcont x hx0 hx1).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact h_step_hyp_45490 x t hx0 hx1
  have hε : Tendsto (fun r : ℝ => K * (1 + r) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K
    simpa [Function.comp_def] using h1
  have key := ConvexMeasureNs1450.convex_measure_prop_of_diff_integrable_lem (f := IsLogCardAbsLePred D σ ξ h) (x0 := 3 / 5) (x1 := 2) (by norm_num) hf
    (hint _ le_rfl (by norm_num)) (hint 2 (by norm_num) le_rfl) hε (fun x y h0 h1 => h_step_hyp_45490 x y h0 h1)
  have core_arithmetic_le_lem_2850 := hint 2 (by norm_num) le_rfl
  have h_eq_hyp_3184 := hint (3 / 5) le_rfl (by norm_num)
  push_cast at key core_arithmetic_le_lem_2850 h_eq_hyp_3184
  exact ⟨core_arithmetic_le_lem_2850, h_eq_hyp_3184, key.symm⟩

end ArtinDedekindLSeries.ConvexMeasureNs1062
