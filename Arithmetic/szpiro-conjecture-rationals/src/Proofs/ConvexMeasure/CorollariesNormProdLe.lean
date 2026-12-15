module
public import Proofs.AbelianHeights.CorollariesAbelianHeights750

@[expose] public section

namespace Corollaries

open Real

private theorem norm_prod_le_lem_14 (w : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, ‖w + k‖) * ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm (∏ k ∈ Finset.range n, ‖w + k‖) _, mul_assoc]
    by_cases h : w + n = 0
    · rw [h, norm_zero, zero_mul]
      exact norm_nonneg _
    · rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h, norm_mul]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

private theorem norm_le_lem_122 {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem exp_norm_abs_le_lem_34 (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using neg_le_abs z.im)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h3 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

private theorem convex_measure_ne_zero_lem_4 {s : ℂ} (h : ∀ k : ℤ, s ≠ k) : Complex.sin (π * s) ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k hk
  apply h k
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hpi
  rw [hk]
  ring

private theorem norm_le_lem_1002 {s : ℂ} (h_mem_hyp_3698 : Complex.sin (π * s) ≠ 0) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖ / π := by
  by_cases hG : Complex.Gamma s = 0
  · rw [hG, inv_zero, norm_zero]
    have := Real.pi_pos
    positivity
  · have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have hinv : (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin (π * s) / π := by
      have h1 : Complex.Gamma (1 - s) = π / Complex.sin (π * s) / Complex.Gamma s := by
        rw [← hrefl]
        field_simp
      rw [h1]
      field_simp
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private theorem exp_norm_le_of_prod_lem_2 {s : ℂ} (h_mem_hyp_3698 : Complex.sin (π * s) ≠ 0)
    (hl : -1 / 2 ≤ s.re) (hr : s.re ≤ 25 / 2)
    (mvpoly_poly_tot_deg_le_lem_206 : 1 ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ (Nat.factorial 15 : ℝ) * Real.exp (π * |s.im|) := by
  have hshift : ‖Complex.Gamma (1 - s)‖ ≤ Nat.factorial 15 := by
    have h1 := norm_prod_le_lem_14 (1 - s) 14
    have core_arithmetic_eq_of_has_deriv_lem_2 : (1 - s + ((14 : ℕ) : ℂ)).re = 15 - s.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      norm_num
      ring
    have h2 : ‖Complex.Gamma (1 - s + ((14 : ℕ) : ℂ))‖ ≤ Real.Gamma (15 - s.re) := by
      rw [← core_arithmetic_eq_of_has_deriv_lem_2]
      exact norm_le_lem_122 (by rw [core_arithmetic_eq_of_has_deriv_lem_2]; linarith)
    have h3 : Real.Gamma (15 - s.re) ≤ Real.Gamma 16 :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; norm_num) (by linarith)
    have h4 : Real.Gamma 16 = Nat.factorial 15 := by
      rw [show (16 : ℝ) = ((15 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have h5 : ‖Complex.Gamma (1 - s)‖ ≤
        (∏ k ∈ Finset.range 14, ‖1 - s + k‖) * ‖Complex.Gamma (1 - s)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) mvpoly_poly_tot_deg_le_lem_206
    linarith
  have h_norm_hyp_90 : ‖Complex.sin (π * s)‖ ≤ Real.exp (π * |s.im|) := by
    refine (exp_norm_abs_le_lem_34 _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  have hfac : (0 : ℝ) ≤ Nat.factorial 15 := by positivity
  calc ‖(Complex.Gamma s)⁻¹‖ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖ / π :=
        norm_le_lem_1002 h_mem_hyp_3698
    _ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖ :=
        div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ ≤ (Nat.factorial 15 : ℝ) * Real.exp (π * |s.im|) :=
        mul_le_mul hshift h_norm_hyp_90 (norm_nonneg _) hfac

private theorem exp_le_lem_206 {x : ℝ} (hx : 0 ≤ x) :
    (Nat.factorial 15 : ℝ) * Real.exp (π * x) ≤ Real.exp (31 + 4 * x) := by
  have h31 : (Nat.factorial 15 : ℝ) ≤ Real.exp 31 := by
    have he := Real.exp_one_gt_d9
    have deriv_coeff_nat_deg_le_lem_6 : Real.exp 31 = Real.exp 1 ^ 31 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [deriv_coeff_nat_deg_le_lem_6]
    calc (Nat.factorial 15 : ℝ) ≤ 2.7182818283 ^ 31 := by norm_num [Nat.factorial]
      _ ≤ Real.exp 1 ^ 31 := pow_le_pow_left₀ (by norm_num) he.le 31
  have h4 : Real.exp (π * x) ≤ Real.exp (4 * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.pi_le_four hx)
  rw [Real.exp_add]
  exact mul_le_mul h31 h4 (Real.exp_pos _).le (Real.exp_pos _).le

private theorem norm_prod_le_lem_10 {s : ℂ} (h : ∀ k : ℕ, 1 ≤ ‖1 - s + k‖) :
    1 ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ := by
  calc (1 : ℝ) = ∏ _k ∈ Finset.range 14, (1 : ℝ) := by simp
    _ ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun k _ => h k)

private theorem norm_prod_le_lem_4 {s : ℂ} (h : s.re = 25 / 2) :
    1 ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ := by
  calc (1 : ℝ) ≤ ∏ k ∈ Finset.range 14, |(k : ℝ) - 23 / 2| := by
        norm_num [Finset.prod_range_succ, abs_of_neg, abs_of_pos]
    _ ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => ?_)
      refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re, h]
      congr 1
      ring

private theorem exp_norm_le_of_abs_lem_6 {s : ℂ} (h0 : 0 ≤ s.re) (h12 : s.re ≤ 12)
    (h1 : |s.im| ≤ 1) : ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp 35 := by
  set U : Set ℂ := Complex.reProdIm (Set.Ioo (-1 / 2 : ℝ) (25 / 2)) (Set.Ioo (-1 : ℝ) 1) with hU
  have hbdd : Bornology.IsBounded U :=
    (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hd : DiffContOnCl ℂ (fun z => (Complex.Gamma z)⁻¹) U :=
    Complex.differentiable_one_div_Gamma.diffContOnCl
  have polynomial_rings_eq_lem_148 : s ∈ closure U := by
    rw [hU, Complex.closure_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
      Complex.mem_reProdIm]
    exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h1⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hd (fun z hz => ?_) polynomial_rings_eq_lem_148
  rw [hU, Complex.frontier_reProdIm, closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    frontier_Ioo (by norm_num), frontier_Ioo (by norm_num)] at hz
  simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_Icc] at hz
  have hb : -1 / 2 ≤ z.re ∧ z.re ≤ 25 / 2 ∧ |z.im| ≤ 1 := by
    rcases hz with ⟨⟨ha, hb⟩, hc | hc⟩ | ⟨ha | ha, hb, hc⟩ <;>
      refine ⟨by linarith, by linarith, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  have hbound : ‖(Complex.Gamma z)⁻¹‖ ≤ (Nat.factorial 15 : ℝ) * Real.exp (π * |z.im|) := by
    rcases hz with ⟨-, hc⟩ | ⟨ha | ha, -⟩
    · have core_arithmetic_eq_of_has_deriv_lem : 1 ≤ |z.im| := by rcases hc with hc | hc <;> simp [hc]
      refine exp_norm_le_of_prod_lem_2                   ?_ hb.1 hb.2.1 (norm_prod_le_lem_10 fun k => ?_)
      · refine convex_measure_ne_zero_lem_4 fun             k hk => ?_
        have := congrArg Complex.im    hk
        simp only [Complex.intCast_im] at this
        rw [this, abs_zero] at core_arithmetic_eq_of_has_deriv_lem
        norm_num at core_arithmetic_eq_of_has_deriv_lem
      · refine core_arithmetic_eq_of_has_deriv_lem.trans (le_of_eq_of_le ?_ (Complex.abs_im_le_norm _))
        simp
    · refine exp_norm_le_of_prod_lem_2 ?_ hb.1 hb.2.1 (norm_prod_le_lem_10 fun k => ?_)
      · refine convex_measure_ne_zero_lem_4 fun k hk => ?_
        have := congrArg Complex.re hk
        simp only [Complex.intCast_re] at this
        have h2 : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
        have h3 : 2 * k = -1 := by exact_mod_cast h2
        omega
      · refine le_trans ?_ (Complex.re_le_norm _)
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re, ha]
        have := k.cast_nonneg (α := ℝ)
        linarith
    · refine exp_norm_le_of_prod_lem_2 ?_ hb.1 hb.2.1 (norm_prod_le_lem_4 ha)
      refine convex_measure_ne_zero_lem_4 fun k hk => ?_
      have := congrArg Complex.re hk
      simp only [Complex.intCast_re] at this
      have h2 : ((2 * k : ℤ) : ℝ) = 25 := by push_cast; linarith
      have h3 : 2 * k = 25 := by exact_mod_cast h2
      omega
  refine hbound.trans ((exp_le_lem_206 (abs_nonneg _)).trans ?_)
  exact Real.exp_le_exp.mpr (by linarith [hb.2.2])

theorem convex_measure_eq_lem_1650 : IsAbelianHeightsEqPred158 := by
  unfold IsAbelianHeightsEqPred158 IsNormAbsLePred4 abelianHeightsDef_750
  intro s h0 h12
  push_cast
  have ht := abs_nonneg s.im
  rcases le_or_gt |s.im| 1 with h1 | h1
  · exact (exp_norm_le_of_abs_lem_6 h0 h12 h1).trans (Real.exp_le_exp.mpr (by nlinarith))
  · have h_mem_hyp_3698 : Complex.sin (π * s) ≠ 0 := by
      refine convex_measure_ne_zero_lem_4 fun k hk => ?_
      have := congrArg Complex.im hk
      simp only [Complex.intCast_im] at this
      rw [this, abs_zero] at h1
      norm_num at h1
    have mvpoly_poly_tot_deg_le_lem_206 : 1 ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ := by
      refine norm_prod_le_lem_10 fun k =>
        h1.le.trans (le_of_eq_of_le ?_ (Complex.abs_im_le_norm _))
      simp
    refine (exp_norm_le_of_prod_lem_2 h_mem_hyp_3698 (by linarith) (by linarith) mvpoly_poly_tot_deg_le_lem_206).trans ?_
    refine (exp_le_lem_206 ht).trans (Real.exp_le_exp.mpr ?_)
    nlinarith

end Corollaries
