import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart3
import Proofs.ConvexMeasure.DeductionNormLe326

namespace Deduction
namespace Core
namespace ConvexMeasureNs42

open Complex Filter Topology MeasureTheory

private lemma convex_measure_eq_zero_lem_988 (x : ℝ) (hx : 2 ≤ x) (t : ℝ)
    (ht : t ∉ Set.Icc (1 : ℝ) x) : IsCoreArithmeticLePred88 x t = 0 := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  unfold IsCoreArithmeticLePred88
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; rcases ht with h | h <;> linarith)

private lemma cont_eq_lem_234 (x : ℝ) (hx : 2 ≤ x) :
    Continuous (fun t : ℝ => integralDef_8 x (2 + t * I)) := by
  have coeff_ne_zero_of_val_lem : ∀ t : ℝ, (2 + t * I : ℂ) ≠ 0 ∧ (2 + t * I : ℂ) ≠ -1 := by
    intro t
    constructor
    · intro h
      have := congrArg Complex.re h
      simp at this
    · intro h
      have := congrArg Complex.re h
      norm_num at this
  have heq : (fun t : ℝ => integralDef_8 x (2 + t * I)) = fun t : ℝ =>
      (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ ((2 + t * I) + 1) + (x : ℂ) ^ ((2 + t * I) + 1)) /
        ((2 + t * I) * ((2 + t * I) + 1)) := by
    funext t
    exact convex_measure_eq_lem_2766 x hx _ (coeff_ne_zero_of_val_lem t).1 (coeff_ne_zero_of_val_lem t).2
  rw [heq]
  have hc : Continuous (fun t : ℝ => (2 + t * I : ℂ) + 1) := by fun_prop
  have hx0 : (x : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  refine Continuous.div ?_ ?_ ?_
  · refine Continuous.add (Continuous.sub continuous_const
      (Continuous.mul continuous_const (hc.const_cpow (Or.inl two_ne_zero)))) ?_
    exact hc.const_cpow (Or.inl hx0)
  · fun_prop
  · intro t
    refine mul_ne_zero (coeff_ne_zero_of_val_lem t).1 ?_
    intro h
    have := congrArg Complex.re h
    norm_num at this

theorem integrable_measurable_eq_lem_2 (x : ℝ) (hx : 2 ≤ x) : Integrable (fun t : ℝ => integralDef_8 x (2 + t * I)) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (x ^ 3 + 9 * x))
    (cont_eq_lem_234 x hx).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have := norm_le_lem_496 x hx t
  rw [div_eq_mul_inv] at this
  exact this

private lemma convex_measure_eq_lem_5754 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) :
    mellin (fun t : ℝ => ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ)) s = integralDef_8 x s := by
  unfold mellin integralDef_8
  rw [intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t (ht : t ∈ Set.Ioc (1 : ℝ) x) => (show (0 : ℝ) < t from lt_trans one_pos ht.1))]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [smul_eq_mul]
    ring
  · intro t ht
    have h0 : IsCoreArithmeticLePred88 x t = 0 := by
      have hn : ¬ (1 < t ∧ t ≤ x) := ht.2
      unfold IsCoreArithmeticLePred88
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; exact hn ⟨by linarith, by linarith⟩)
    simp [h0]

theorem convex_measure_eq_of_integral_lem_8 (x : ℝ) (hx : 2 ≤ x) (u : ℝ) (hu : 0 < u) :
    ∫ t : ℝ, (u : ℂ) ^ (-(2 + t * I)) * integralDef_8 x (2 + t * I) = 2 * Real.pi * (IsCoreArithmeticLePred88 x u : ℂ) := by
  have hcont : Continuous (fun t : ℝ => ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (cont_le_lem_12 x hx)
  have hf : MellinConvergent (fun t : ℝ => ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ)) ((2 : ℝ) : ℂ) := by
    unfold MellinConvergent
    have h_eq_hyp_9734 : (fun t : ℝ => (t : ℂ) ^ (((2 : ℝ) : ℂ) - 1) • ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ)) =
        fun t : ℝ => (t : ℂ) * ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ) := by
      funext t
      norm_num
    rw [h_eq_hyp_9734]
    refine Integrable.integrableOn ?_
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := x)) fun t ht => ?_
    simp [convex_measure_eq_zero_lem_988 x hx t ht]
  have hFf : VerticalIntegrable (mellin (fun t : ℝ => ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ))) 2 := by
    unfold VerticalIntegrable
    simp only [convex_measure_eq_lem_5754 x hx, Complex.ofReal_ofNat]
    exact integrable_measurable_eq_lem_2 x hx
  have key := mellinInv_mellin_eq 2 (fun t : ℝ => ((IsCoreArithmeticLePred88 x t : ℝ) : ℂ)) hu hf hFf
    hcont.continuousAt
  simp only [mellinInv, convex_measure_eq_lem_5754 x hx, Complex.ofReal_ofNat, smul_eq_mul,
    Complex.real_smul] at key
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    exact_mod_cast mul_ne_zero two_ne_zero this
  rw [← key]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel hπ, one_mul]

end ConvexMeasureNs42
end Core
end Deduction
