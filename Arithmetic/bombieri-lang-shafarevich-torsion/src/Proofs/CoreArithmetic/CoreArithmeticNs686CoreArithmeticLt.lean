import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs2620DiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.CoreArithmeticNs686

open Metric Filter Function Complex

noncomputable def IsCoreArithmeticLtPred60 (f : ℂ → ℂ) : ℂ → ℂ := fun u => if 0 < u.im then f u else 0

theorem core_arithmetic_prop_lem_3132 (f : ℂ → ℂ) (hper : ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, f (u + 1) = f u) :
    Periodic (IsCoreArithmeticLtPred60 f) 1 := by
  intro u
  have core_arithmetic_eq_of_has_deriv_lem : (u + 1).im = u.im := by simp
  unfold IsCoreArithmeticLtPred60
  rw [core_arithmetic_eq_of_has_deriv_lem]
  split_ifs with h
  · exact hper u h
  · rfl

theorem core_arithmetic_lt_lem_646 (f : ℂ → ℂ) {u : ℂ} (hu : u ∈ PolynomialRingsNs360.MatrixLinearNs4) : IsCoreArithmeticLtPred60 f u = f u := by
  have h : 0 < u.im := hu
  simp [IsCoreArithmeticLtPred60, h]

theorem diff_prop_of_diff_on_lem_10 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f PolynomialRingsNs360.MatrixLinearNs4) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (IsCoreArithmeticLtPred60 f) u := by
  have hopen : IsOpen PolynomialRingsNs360.MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im
  have hmem : PolynomialRingsNs360.MatrixLinearNs4 ∈ nhds u := hopen.mem_nhds hu
  have hfu : DifferentiableAt ℂ f u := (hf u hu).differentiableAt hmem
  refine hfu.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with v core_arithmetic_eq_lem_15176
  exact core_arithmetic_lt_lem_646 f core_arithmetic_eq_lem_15176

theorem norm_le_of_abs_lem_34 (f : ℂ → ℂ) (K : ℝ) (hper : ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, f (u + 1) = f u)
    (hb : ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, |u.re| ≤ 1 → ‖f u‖ ≤ K) (u : ℂ) : ‖IsCoreArithmeticLtPred60 f u‖ ≤ max K 0 := by
  by_cases h : 0 < u.im
  · have hp := core_arithmetic_prop_lem_3132 f hper
    have e1 : IsCoreArithmeticLtPred60 f (u - (⌊u.re⌋ : ℤ) * 1) = IsCoreArithmeticLtPred60 f u := hp.sub_int_mul_eq ⌊u.re⌋
    rw [← e1]
    have core_arithmetic_eq_lem_15176 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im = u.im := by simp
    have h_eq_hyp_956 : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).re = Int.fract u.re := by
      show _ = u.re - (⌊u.re⌋ : ℝ)
      simp
    have hmem : (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1) ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
      show 0 < (u - ((⌊u.re⌋ : ℤ) : ℂ) * 1).im
      rw [core_arithmetic_eq_lem_15176]; exact h
    rw [core_arithmetic_lt_lem_646 f hmem]
    refine le_trans (hb _ hmem ?_) (le_max_left _ _)
    rw [h_eq_hyp_956, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · simp [IsCoreArithmeticLtPred60, h]

end PolynomialRingsNs360.I.CoreArithmeticNs686

namespace PolynomialRingsNs360.I

open Metric Filter Function Complex PolynomialRingsNs360.I.CoreArithmeticNs686

theorem core_arithmetic_eq_lem_7738 : PolynomialRingsNs360.I.CoreArithmeticNs2620.IsDiffOnDiffNormExistsPred8 := by
  intro f K hf hper hb
  have hp := core_arithmetic_prop_lem_3132 f hper
  have hh : (0 : ℝ) < 1 := one_pos
  have h_eventually_hyp_78 : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))
  have h_hol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (IsCoreArithmeticLtPred60 f) z := by
    filter_upwards [h_eventually_hyp_78] with z hz
    exact diff_prop_of_diff_on_lem_10 f hf hz
  have h_bd : Filter.BoundedAtFilter (comap Complex.im atTop) (IsCoreArithmeticLtPred60 f) := by
    refine Asymptotics.IsBigO.of_bound (max K 0) (Eventually.of_forall fun z => ?_)
    simpa using norm_le_of_abs_lem_34 f K hper hb z
  refine ⟨Periodic.cuspFunction 1 (IsCoreArithmeticLtPred60 f), ?_, ?_⟩
  · intro q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    have polynomial_rings_eq_lem_774 : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    by_cases polynomial_rings_eq_lem_1442 : q = 0
    · subst polynomial_rings_eq_lem_1442
      exact Periodic.differentiableAt_cuspFunction_zero hh hp h_hol h_bd
    · have core_arithmetic_eq_of_has_deriv_lem : 0 < (Periodic.invQParam 1 q).im := by
        rw [Periodic.im_invQParam]
        have diff_on_diff_exists_lem_8 : Real.log ‖q‖ < 0 :=
          Real.log_neg (norm_pos_iff.mpr polynomial_rings_eq_lem_1442) polynomial_rings_eq_lem_774
        have hpi := Real.pi_pos
        have : -(1 : ℝ) / (2 * Real.pi) < 0 := by
          apply div_neg_of_neg_of_pos <;> linarith
        nlinarith
      have e := Periodic.qParam_right_inv (h := 1) one_ne_zero polynomial_rings_eq_lem_1442
      rw [← e]
      exact Periodic.differentiableAt_cuspFunction one_ne_zero hp (diff_prop_of_diff_on_lem_10 f hf core_arithmetic_eq_of_has_deriv_lem)
  · intro u hu
    rw [PolynomialRingsNs360.artin_galois_mem_lem_100, Periodic.eq_cuspFunction one_ne_zero hp, core_arithmetic_lt_lem_646 f hu]

end PolynomialRingsNs360.I
