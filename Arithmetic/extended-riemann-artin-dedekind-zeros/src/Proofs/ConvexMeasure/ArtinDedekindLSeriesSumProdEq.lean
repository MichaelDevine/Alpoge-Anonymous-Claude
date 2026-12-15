module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42
public import Proofs.ComplexAnalytic.ComplexAnalyticNs38PolyAbs
public import Proofs.ComplexAnalytic.ComplexAnalyticNs38BlaschkeZeroCount
public import Proofs.ComplexAnalytic.ComplexAnalyticNs38NormLeDiff
public import Proofs.ComplexAnalytic.ComplexAnalyticNs38NormLe8
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ConvexMeasureNs698

theorem sum_prod_eq_of_diff_lem {n : ℕ} (ρ : Fin n → ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : Differentiable ℂ g) (hz : (∏ i, (z - ρ i)) * g z ≠ 0) :
    logDeriv (fun w => (∏ i, (w - ρ i)) * g w) z = ∑ i, (z - ρ i)⁻¹ + logDeriv g z := by
  have hP : ∏ i, (z - ρ i) ≠ 0 := left_ne_zero_of_mul hz
  have h_ne_zero_hyp_186 : g z ≠ 0 := right_ne_zero_of_mul hz
  have hi : ∀ i, z - ρ i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  have h_eq_hyp_9734 : (fun w => ∏ i, (w - ρ i)) = ∏ i ∈ Finset.univ, fun w => w - ρ i := by
    funext w; rw [Finset.prod_apply]
  show logDeriv ((fun w => ∏ i, (w - ρ i)) * g) z = _
  rw [logDeriv_mul z hP h_ne_zero_hyp_186 (by fun_prop) (hg z), h_eq_hyp_9734,
    logDeriv_prod (fun i _ => hi i) (fun i _ => by fun_prop)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [logDeriv_apply]

theorem integral_le_lem_120 (a γ t : ℝ) (ha : 0 < a) :
    ∫ u in t..t + 1, a / (a ^ 2 + (u - γ) ^ 2) ≤ Real.pi := by
  have hpos : ∀ u : ℝ, 0 < a ^ 2 + (u - γ) ^ 2 := fun u => by positivity
  have hderiv : ∀ u, HasDerivAt (fun u => Real.arctan ((u - γ) / a))
      (a / (a ^ 2 + (u - γ) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun u => (u - γ) / a) (1 / a) u :=
      ((hasDerivAt_id' u).sub_const γ).div_const a
    convert h1.arctan using 1
    field_simp
  have hcont : Continuous fun u : ℝ => a / (a ^ 2 + (u - γ) ^ 2) :=
    continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((t + 1 - γ) / a),
    Real.neg_pi_div_two_lt_arctan ((t - γ) / a)]

theorem mvpoly_poly_exists_of_ideal_prime_lem_4 (D : ConvexMeasureNs50 sh) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : D.idx) (c : ℂ), c.re = 2 →
    ∃ (n : ℕ) (ρ : Fin n → ℂ), (n : ℝ) ≤ L * Real.log (2 + |c.im|) ∧ (∀ i, (ρ i).re ≤ 1 / 2) ∧
      ∀ z, ‖z - c‖ ≤ 13 / 8 → D.fn k z ≠ 0 →
        ‖logDeriv (D.fn k) z - ∑ i, (z - ρ i)⁻¹‖ ≤ L * Real.log (2 + |c.im|) := by
  obtain ⟨K, hK⟩ := ComplexAnalyticNs38.diff_exp_norm_ne_zero_lem
  set C := D.C with h_step_hyp_33144
  set B := D.B with h_step_hyp_21066
  set a := Real.log (C ^ 2 + 2) + |B| * Real.log 3 with h_step_hyp_44200
  set h_eq_hyp_7516 := a / Real.log 2 + |B| with h_step_hyp_33660
  set h_step_hyp_60294 := 1 + Real.log 14 / Real.log (15 / 14) with h_step_hyp_12458
  set L := (1 / Real.log (15 / 14) + |K| * h_step_hyp_60294) * h_eq_hyp_7516 with h_log_abs_hyp_20
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_le_hyp_540 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h_log_le_hyp_802 : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have h_log_lt_hyp_8 : 0 < Real.log (15 / 14) := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a := add_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg C]))
    (mul_nonneg (abs_nonneg B) h_log_le_hyp_540)
  have h_eq_hyp_5540 : 0 ≤ h_eq_hyp_7516 := add_nonneg (div_nonneg ha0 polynomial_rings_mem_of_mvpoly_poly_lem_170.le) (abs_nonneg B)
  have h_le_hyp_10198 : 0 ≤ h_step_hyp_60294 := add_nonneg zero_le_one (div_nonneg h_log_le_hyp_802 h_log_lt_hyp_8.le)
  have h_le_hyp_7344 : 0 ≤ L := mul_nonneg (add_nonneg (div_nonneg zero_le_one h_log_lt_hyp_8.le)
    (mul_nonneg (abs_nonneg K) h_le_hyp_10198)) h_eq_hyp_5540
  refine ⟨L, h_le_hyp_7344, fun k c hc => ?_⟩
  set x := |c.im| with h_step_hyp_6264
  have hx0 : 0 ≤ x := abs_nonneg _
  have hfc : D.fn k c ≠ 0 := D.prop_fld_1352 k c (by rw [hc]; norm_num)
  have h_step_hyp_13646 : c = 2 + (c.im : ℂ) * I := by apply Complex.ext <;> simp [hc]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 / C ≤ ‖D.fn k c‖ := by
    have h := D.lower k c.im
    rwa [← h_step_hyp_13646] at h
  have h_lt_hyp_366 : 0 < C := by
    by_contra hC
    push_neg at hC
    have h := D.abelian_heights_le_lem_190 k c (by rw [hc]; norm_num)
    have h1 : C * (1 + ‖c‖) ^ B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    exact hfc (norm_le_zero_iff.mp (h.trans h1))
  set Y := (5 + x) ^ |B| with h_step_hyp_54166
  have h_le_hyp_11368 : 1 ≤ Y := Real.one_le_rpow (by linarith) (abs_nonneg B)
  set M := C ^ 2 * Y + 2 with h_step_hyp_22732
  have hM2 : 2 ≤ M := by nlinarith [sq_nonneg C]
  have hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖D.fn k z‖ ≤ M * ‖D.fn k c‖ := by
    intro z hz
    have core_arithmetic_eq_of_has_deriv_lem_2 : 0 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - c)).trans hz
      rw [sub_re, hc] at h1
      linarith [(abs_le.mp h1).1]
    have core_arithmetic_mem_lem_832 : ‖c‖ ≤ 2 + x := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc] at h
      norm_num at h
      linarith
    have h_mem_hyp_3560 : ‖z‖ ≤ 4 + x := by
      have h := norm_add_le (z - c) c
      rw [sub_add_cancel] at h
      linarith
    have hgr := D.abelian_heights_le_lem_190 k z core_arithmetic_eq_of_has_deriv_lem_2
    have deriv_coeff_nat_deg_le_lem_6 : (1 + ‖z‖) ^ B ≤ Y := by
      calc (1 + ‖z‖) ^ B ≤ (1 + ‖z‖) ^ |B| :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_abs_self B)
        _ ≤ Y := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg B)
    have h_step_hyp_33500 : ‖D.fn k z‖ ≤ C * Y := hgr.trans (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 h_lt_hyp_366.le)
    calc ‖D.fn k z‖ ≤ C * Y := h_step_hyp_33500
      _ = C ^ 2 * Y * (1 / C) := by field_simp
      _ ≤ C ^ 2 * Y * ‖D.fn k c‖ := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 (by positivity)
      _ ≤ M * ‖D.fn k c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h_log_le_hyp_570 : Real.log (5 + x) ≤ Real.log 3 + Real.log (2 + x) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have h_step_hyp_15620 : 0 ≤ Real.log (2 + x) := polynomial_rings_mem_of_mvpoly_poly_lem_170.le.trans h_log_eq_hyp_6
  have h_le_hyp_3986 : Real.log M ≤ h_eq_hyp_7516 * Real.log (2 + x) := by
    have h_step_hyp_39898 : M ≤ (C ^ 2 + 2) * Y := by nlinarith [sq_nonneg C]
    have val_fld_2448 := mul_le_mul_of_nonneg_left h_log_le_hyp_570 (abs_nonneg B)
    have prop_fld_1970 : a ≤ a / Real.log 2 * Real.log (2 + x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170]
      exact mul_le_mul_of_nonneg_left h_log_eq_hyp_6 ha0
    calc Real.log M ≤ Real.log ((C ^ 2 + 2) * Y) := Real.log_le_log (by linarith) h_step_hyp_39898
      _ = Real.log (C ^ 2 + 2) + |B| * Real.log (5 + x) := by
          rw [Real.log_mul (by positivity) (by positivity), h_step_hyp_54166, Real.log_rpow (by linarith)]
      _ ≤ a + |B| * Real.log (2 + x) := by rw [h_step_hyp_44200]; linarith
      _ ≤ h_eq_hyp_7516 * Real.log (2 + x) := by rw [h_step_hyp_33660, add_mul]; linarith
  have h_log_eq_hyp : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨n, ρ, g, hρ, hg, hg0, hfg⟩ := ComplexAnalyticNs38.factor_zeros_in_closed_ball (D.fn k) c (D.poly_nat_deg_le_of_diff_norm_lem k) hfc
  have hn := ComplexAnalyticNs38.blaschke_zero_count_mul_log_le_log_bound (D.fn k) g c n ρ M hg hρ hfg hfc hM
  have hq := ComplexAnalyticNs38.norm_le_of_diff_lem_12 (D.fn k) g c n ρ M hg hρ hfg hfc hM
  set A := Real.log M + n * Real.log 14 with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : 0 ≤ A := add_nonneg h_log_eq_hyp (mul_nonneg (Nat.cast_nonneg n) h_log_le_hyp_802)
  have matrix_linear_eq_lem_5150 : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖ := by
    intro z hz
    calc ‖g z‖ ≤ M * 14 ^ n * ‖g c‖ := hq z hz
      _ = Real.exp A * ‖g c‖ := by
          rw [h_step_hyp_60346, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
  have hBC := hK g c A hg hg0 h_ne_zero_hyp_1368 matrix_linear_eq_lem_5150
  have hn' : (n : ℝ) ≤ Real.log M / Real.log (15 / 14) := by
    rw [le_div_iff₀ h_log_lt_hyp_8]; exact hn
  have h_le_hyp_5122 : L * Real.log (2 + x) = h_eq_hyp_7516 * Real.log (2 + x) / Real.log (15 / 14) +
      |K| * (h_step_hyp_60294 * (h_eq_hyp_7516 * Real.log (2 + x))) := by
    rw [h_log_abs_hyp_20]; ring
  have h_prod_mem_hyp_4 : 0 ≤ |K| * (h_step_hyp_60294 * (h_eq_hyp_7516 * Real.log (2 + x))) := by positivity
  have h_eq_hyp_6100 : 0 ≤ h_eq_hyp_7516 * Real.log (2 + x) / Real.log (15 / 14) := by positivity
  have hA : A ≤ h_step_hyp_60294 * (h_eq_hyp_7516 * Real.log (2 + x)) := by
    have h1 : (n : ℝ) * Real.log 14 ≤ Real.log M / Real.log (15 / 14) * Real.log 14 :=
      mul_le_mul_of_nonneg_right hn' h_log_le_hyp_802
    calc A = Real.log M + n * Real.log 14 := rfl
      _ ≤ Real.log M + Real.log M / Real.log (15 / 14) * Real.log 14 := by linarith
      _ = h_step_hyp_60294 * Real.log M := by rw [h_step_hyp_12458]; ring
      _ ≤ h_step_hyp_60294 * (h_eq_hyp_7516 * Real.log (2 + x)) := mul_le_mul_of_nonneg_left h_le_hyp_3986 h_le_hyp_10198
  refine ⟨n, ρ, ?_, ?_, ?_⟩
  · have h1 : Real.log M / Real.log (15 / 14) ≤ h_eq_hyp_7516 * Real.log (2 + x) / Real.log (15 / 14) := by
      gcongr
    linarith
  · intro i
    by_contra h
    push_neg at h
    exact D.prop_fld_1352 k (ρ i) h (by
      rw [hfg]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)) _)
  · intro z hz hfz
    have h_eq_hyp_9734 : D.fn k = fun w => (∏ i, (w - ρ i)) * g w := funext hfg
    have hz' : (∏ i, (z - ρ i)) * g z ≠ 0 := by rw [← hfg]; exact hfz
    rw [h_eq_hyp_9734, sum_prod_eq_of_diff_lem ρ g z hg hz', add_sub_cancel_left]
    calc ‖logDeriv g z‖ ≤ K * A := hBC z hz
      _ ≤ |K| * A := mul_le_mul_of_nonneg_right (le_abs_self K) h_ne_zero_hyp_1368
      _ ≤ |K| * (h_step_hyp_60294 * (h_eq_hyp_7516 * Real.log (2 + x))) := mul_le_mul_of_nonneg_left hA (abs_nonneg K)
      _ ≤ L * Real.log (2 + x) := by linarith

end ConvexMeasureNs698

theorem ConvexMeasureNs50.artin_galois_prop_of_galois_matrix_lem (D : ConvexMeasureNs50 sh) : ∃ C : ℝ,
    (∀ (k : D.idx) (δ t : ℝ), 0 < δ → δ ≤ 1 →
      ∫ s in t..t + 1, |D.mvpolyPolyIdealDef k δ s| ≤ C * Real.log (2 + |t|)) ∧
    ∀ (k : D.idx) (δ : ℝ) (s : ℂ), 0 < δ → δ ≤ 1 → 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv (D.fn k) s‖ ≤ C * Real.log (2 + |s.im|) / δ := by
  obtain ⟨L, h_le_hyp_4022, hL⟩ := ConvexMeasureNs698.mvpoly_poly_exists_of_ideal_prime_lem_4 D
  have hpi := Real.pi_pos
  refine ⟨2 * (Real.pi + 1) * L, ?_, ?_⟩
  · intro k δ t hδ hδ1
    set c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * I with h_step_hyp_53444
    have h_step_hyp_11546 : c.re = 2 := by simp [c]
    have h_step_hyp_14640 : c.im = t + 1 / 2 := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c h_step_hyp_11546
    rw [h_step_hyp_14640] at hn hE
    set matrixLinearDef_900 := Real.log (2 + |t + 1 / 2|) with h_step_hyp_51992
    have h_eq_hyp_3330 : 0 ≤ matrixLinearDef_900 := Real.log_nonneg (by linarith [abs_nonneg (t + 1 / 2)])
    have h_step_hyp_5014 : matrixLinearDef_900 ≤ 2 * Real.log (2 + |t|) := by
      have ht := abs_add_le t (1 / 2)
      have matrix_linear_exists_lem_1318 := abs_nonneg t
      rw [h_step_hyp_51992, ← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith [abs_nonneg (t + 1 / 2)])
      rw [show (2 + |t|) ^ (2 : ℝ) = (2 + |t|) ^ (2 : ℕ) by norm_cast]
      norm_num at ht ⊢
      nlinarith
    set P : Fin n → ℝ → ℝ := fun i u =>
      (1 / 2 + δ - (ρ i).re) / ((1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2) with h_step_hyp_50862
    have hai : ∀ i, 0 < 1 / 2 + δ - (ρ i).re := fun i => by linarith [hρ i]
    have h_prod_le_hyp_2 : ∀ i u, 0 ≤ P i u := fun i u => div_nonneg (hai i).le (by positivity)
    have hcont : ∀ i, Continuous (P i) := fun i => by
      have hpos : ∀ u : ℝ, 0 < (1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2 :=
        fun u => by have := hai i; positivity
      exact continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
    have matrix_linear_exists_lem_288 : ∀ u ∈ Set.Icc t (t + 1), |D.mvpolyPolyIdealDef k δ u| ≤ ∑ i, P i u + L * matrixLinearDef_900 := by
      intro u hu
      set s : ℂ := 1 / 2 + δ + u * I with h_step_hyp_2560
      have hr : (s - c).re = δ - 3 / 2 := by simp [s, c]; ring
      have hi : (s - c).im = u - t - 1 / 2 := by simp [s, c]; ring
      have mvpoly_poly_supp_mem_lem_114 : ‖s - c‖ ≤ 13 / 8 := by
        have hsq : ‖s - c‖ ^ 2 ≤ (13 / 8) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
          nlinarith [hu.1, hu.2]
        nlinarith [norm_nonneg (s - c)]
      have matrix_eq_lem_1888 : D.fn k s ≠ 0 := D.prop_fld_1352 k s (by simp [s]; linarith)
      have h_exp_le_hyp_114 := hE s mvpoly_poly_supp_mem_lem_114 matrix_eq_lem_1888
      have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ i, ((s - ρ i)⁻¹).re = P i u := by
        intro i
        have h1 : (s - ρ i).re = 1 / 2 + δ - (ρ i).re := by simp [s]
        have h2 : (s - ρ i).im = u - (ρ i).im := by simp [s]
        rw [Complex.inv_re, Complex.normSq_apply, h1, h2, h_step_hyp_50862]
        ring
      have hw : D.mvpolyPolyIdealDef k δ u = (∑ i, (s - ρ i)⁻¹).re +
          (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re := by
        rw [ConvexMeasureNs50.mvpolyPolyIdealDef, ← Complex.add_re, add_sub_cancel]
      rw [hw, Complex.re_sum]
      simp only [core_arithmetic_eq_of_has_deriv_lem_2]
      calc |∑ i, P i u + (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re|
          ≤ |∑ i, P i u| + |(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re| := abs_add_le _ _
        _ ≤ ∑ i, P i u + L * matrixLinearDef_900 := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => h_prod_le_hyp_2 i u)]
          exact add_le_add le_rfl ((Complex.abs_re_le_norm _).trans h_exp_le_hyp_114)
    have h_step_hyp_31358 : IntervalIntegrable (fun u => ∑ i, P i u) volume t (t + 1) :=
      (continuous_finset_sum _ fun i _ => hcont i).intervalIntegrable _ _
    have h_step_hyp_30656 : ∀ i, ∫ u in t..t + 1, P i u ≤ Real.pi := fun i =>
      ConvexMeasureNs698.integral_le_lem_120 _ _ t (hai i)
    calc ∫ s in t..t + 1, |D.mvpolyPolyIdealDef k δ s| ≤ ‖∫ s in t..t + 1, |D.mvpolyPolyIdealDef k δ s|‖ :=
          Real.le_norm_self _
      _ ≤ ∫ u in t..t + 1, (∑ i, P i u + L * matrixLinearDef_900) := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · exact Filter.Eventually.of_forall fun u hu => by
              rw [Real.norm_eq_abs, abs_abs]; exact matrix_linear_exists_lem_288 u ⟨hu.1.le, hu.2⟩
          · exact h_step_hyp_31358.add intervalIntegrable_const
      _ = (∑ i, ∫ u in t..t + 1, P i u) + L * matrixLinearDef_900 := by
          rw [intervalIntegral.integral_add h_step_hyp_31358 intervalIntegrable_const,
            intervalIntegral.integral_finset_sum fun i _ => (hcont i).intervalIntegrable _ _,
            intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      _ ≤ (∑ _i : Fin n, Real.pi) + L * matrixLinearDef_900 := by
          gcongr with i
          exact h_step_hyp_30656 i
      _ = n * Real.pi + L * matrixLinearDef_900 := by simp
      _ ≤ (Real.pi + 1) * (L * matrixLinearDef_900) := by nlinarith
      _ ≤ (Real.pi + 1) * (L * (2 * Real.log (2 + |t|))) := by gcongr
      _ = 2 * (Real.pi + 1) * L * Real.log (2 + |t|) := by ring
  · intro k δ s hδ hδ1 hs1 det_eq_lem_132
    set c : ℂ := 2 + (s.im : ℂ) * I with h_step_hyp_53444
    have h_step_hyp_11546 : c.re = 2 := by simp [c]
    have h_step_hyp_14640 : c.im = s.im := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c h_step_hyp_11546
    rw [h_step_hyp_14640] at hn hE
    have mvpoly_poly_supp_mem_lem_114 : ‖s - c‖ ≤ 13 / 8 := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - c)
      have hr : (s - c).re = s.re - 2 := by simp [c]
      have hi : (s - c).im = 0 := by simp [c]
      rw [hr, hi, abs_zero, add_zero] at h
      have : |s.re - 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have matrix_eq_lem_1888 : D.fn k s ≠ 0 := D.prop_fld_1352 k s (by linarith)
    have h_exp_le_hyp_114 := hE s mvpoly_poly_supp_mem_lem_114 matrix_eq_lem_1888
    have hsum : ‖∑ i, (s - ρ i)⁻¹‖ ≤ n / δ := by
      calc ‖∑ i, (s - ρ i)⁻¹‖ ≤ ∑ i, ‖(s - ρ i)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, 1 / δ := Finset.sum_le_sum fun i _ => by
            rw [norm_inv, one_div]
            apply inv_anti₀ hδ
            calc δ ≤ (s - ρ i).re := by rw [sub_re]; linarith [hρ i]
              _ ≤ ‖s - ρ i‖ := Complex.re_le_norm _
        _ = n / δ := by simp [div_eq_mul_inv]
    set matrixLinearDef_900 := Real.log (2 + |s.im|) with h_step_hyp_51992
    have hlg : 0 ≤ matrixLinearDef_900 := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have h_le_hyp_9788 : 0 ≤ L * matrixLinearDef_900 := mul_nonneg h_le_hyp_4022 hlg
    calc ‖logDeriv (D.fn k) s‖
        = ‖(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹) + ∑ i, (s - ρ i)⁻¹‖ := by
          rw [sub_add_cancel]
      _ ≤ L * matrixLinearDef_900 + n / δ := (norm_add_le _ _).trans (add_le_add h_exp_le_hyp_114 hsum)
      _ ≤ L * matrixLinearDef_900 / δ + L * matrixLinearDef_900 / δ := by
          gcongr
          exact le_div_self h_le_hyp_9788 hδ hδ1
      _ = 2 * (L * matrixLinearDef_900) / δ := by ring
      _ ≤ 2 * (Real.pi + 1) * L * matrixLinearDef_900 / δ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi.le h_le_hyp_9788])
            (inv_nonneg.mpr hδ.le)

end ArtinDedekindLSeries
