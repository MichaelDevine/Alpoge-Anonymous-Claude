import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart3
import Proofs.ConvexMeasure.DeductionNormLe326
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart5
import Proofs.ConvexMeasure.DeductionSumMem340
import Proofs.ZetaLSeries.DeductionLogEq200

namespace Deduction
namespace Core
namespace ConvexMeasureNs42

open Complex Filter Topology MeasureTheory

private lemma sqrt_eq_lem_16 (a : ℝ) (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def artinGaloisDef_1138 (r k : ℕ) (t : ℝ) : ℂ :=
  (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + (2 + t * I + r))) / 2

private noncomputable def artinGaloisDef_540 (x : ℝ) (r k : ℕ) (t : ℝ) : ℂ :=
  artinGaloisDef_1138 r k t * integralDef_8 x (2 + t * I)

private noncomputable def matrixLinearDef_164 (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (x ^ 3 + 9 * x) * ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * (√(1 + |t|) / (1 + t ^ 2)))

private lemma norm_abs_le_lem_80 (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖artinGaloisDef_1138 r k t‖ ≤ (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|) := by
  set z : ℂ := 2 * (k : ℂ) + (2 + t * I + r) with hz
  have core_arithmetic_eq_of_has_deriv_lem_2 : z.re = 2 * (k : ℝ) + 2 + r := by simp [hz]; ring
  have core_arithmetic_eq_of_has_deriv_lem : z.im = t := by simp [hz]
  have h_le_hyp_5810 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_eq_hyp_2206 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have h_step_hyp_21172 : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [core_arithmetic_eq_of_has_deriv_lem_2] at this
    simp at this
    linarith
  have core_arithmetic_exists_lem_758 : (k : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : artinGaloisDef_1138 r k t = ((r : ℂ) + t * I) / (2 * ((k : ℂ) + 1) * z) := by
    unfold artinGaloisDef_1138
    rw [← hz]
    field_simp
    rw [hz]
    ring
  have hnk : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnum : ‖(r : ℂ) + t * I‖ ≤ 1 + |t| := by
    calc ‖(r : ℂ) + t * I‖ ≤ ‖(r : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = r + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
      _ ≤ 1 + |t| := by linarith
  have hn2 : ‖z‖ ^ 2 = (2 * (k : ℝ) + 2 + r) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem]; ring
  rw [heq, norm_div, norm_mul, norm_mul, hnk, Complex.norm_two,
    sqrt_eq_lem_16 _ (by positivity)]
  set a : ℝ := (k : ℝ) + 1 with ha
  set u : ℝ := |t| with hu
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by rw [ha]; linarith
  have hu0 : 0 ≤ u := abs_nonneg t
  have polynomial_rings_eq_lem_2624 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  set p : ℝ := √(1 + u) with hp
  set q : ℝ := √a with hq
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have norm_le_lem_540 : q ^ 2 = a := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have polynomial_rings_eq_lem_1442 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have core_arithmetic_le_lem_1142 : 0 < ‖z‖ := norm_pos_iff.mpr h_step_hyp_21172
  have hnorm : 0 ≤ ‖(r : ℂ) + t * I‖ := norm_nonneg _
  have hpq : p * q ≤ 2 * ‖z‖ := by
    have h1 : (p * q) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, norm_le_lem_540, hn2, polynomial_rings_eq_lem_2624]
      nlinarith [sq_nonneg (u - a)]
    nlinarith [mul_pos hp0 polynomial_rings_eq_lem_1442]
  rw [div_le_iff₀ (by positivity)]
  calc ‖(r : ℂ) + t * I‖ ≤ p ^ 2 := by rw [hp2]; exact hnum
    _ ≤ (a * q)⁻¹ * p * (2 * a * ‖z‖) := by
      rw [show (a * q)⁻¹ * p * (2 * a * ‖z‖) = p * (2 * ‖z‖) / q by field_simp]
      rw [le_div_iff₀ polynomial_rings_eq_lem_1442]
      nlinarith [mul_le_mul_of_nonneg_left hpq hp0.le]

private lemma integrable_abs_eq_lem_4 : Integrable (fun t : ℝ => √(1 + |t|) / (1 + t ^ 2)) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + ‖t‖) ^ (-((3 : ℝ) / 2)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul 2)
    ((Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), sqrt_eq_lem_16 _ (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set u : ℝ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have polynomial_rings_eq_lem_2624 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [polynomial_rings_eq_lem_2624]
  set p : ℝ := √(1 + u) with hp
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma convex_measure_eq_lem_1154 (x : ℝ) (r k : ℕ) (t : ℝ) :
    artinGaloisDef_540 x r k t = (1 / (2 * ((k : ℂ) + 1))) * integralDef_8 x (2 + t * I) -
      integralDef_8 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := by
  have h1 : (2 : ℂ) + t * I - (-(2 * (k : ℂ) + r)) = 2 * (k : ℂ) + (2 + t * I + r) := by ring
  rw [h1, show (1 : ℂ) / (2 * ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) / 2 by rw [div_div, mul_comm]]
  unfold artinGaloisDef_540 artinGaloisDef_1138
  ring

private lemma convex_measure_le_lem_1842 (r k : ℕ) : (-(2 * (k : ℂ) + r)).re < 2 := by
  have h_le_hyp_5810 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_eq_hyp_2206 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp
  linarith

private lemma integrable_eq_lem_186 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) : Integrable (artinGaloisDef_540 x r k) := by
  have : artinGaloisDef_540 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * integralDef_8 x (2 + t * I) -
      integralDef_8 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (convex_measure_eq_lem_1154 x r k)
  rw [this]
  exact ((integrable_measurable_eq_lem_2 x hx).const_mul _).sub
    (integrable_eq_lem_72 x hx _ (convex_measure_le_lem_1842 r k))

private lemma integral_eq_lem_312 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) :
    ∫ t, artinGaloisDef_540 x r k t = -(2 * Real.pi) * integralDef_8 x (-(2 * (k : ℂ) + r)) := by
  have : artinGaloisDef_540 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * integralDef_8 x (2 + t * I) -
      integralDef_8 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (convex_measure_eq_lem_1154 x r k)
  rw [this, integral_sub ((integrable_measurable_eq_lem_2 x hx).const_mul _)
    (integrable_eq_lem_72 x hx _ (convex_measure_le_lem_1842 r k)), integral_const_mul,
    convex_measure_eq_zero_of_integral_lem_2 x hx, convex_measure_eq_of_integral_lem_18 x hx _ (convex_measure_le_lem_1842 r k)]
  ring

private lemma norm_le_lem_710 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖artinGaloisDef_540 x r k t‖ ≤ matrixLinearDef_164 x k t := by
  unfold artinGaloisDef_540 matrixLinearDef_164
  calc ‖artinGaloisDef_1138 r k t * integralDef_8 x (2 + t * I)‖ = ‖artinGaloisDef_1138 r k t‖ * ‖integralDef_8 x (2 + t * I)‖ := norm_mul _ _
    _ ≤ ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|)) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) :=
      mul_le_mul (norm_abs_le_lem_80 r hr k t) (norm_le_lem_496 x hx t) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private lemma convex_measure_eq_lem_6772 :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma integrable_sum_eq_lem (x : ℝ) (t : ℝ) : Summable (fun k => matrixLinearDef_164 x k t) := by
  unfold matrixLinearDef_164
  exact (convex_measure_eq_lem_6772.mul_right _).mul_left _

private lemma integrable_abs_sum_eq_lem (x : ℝ) : Integrable (fun t => ∑' k, matrixLinearDef_164 x k t) := by
  have : (fun t => ∑' k, matrixLinearDef_164 x k t) = fun t => ((x ^ 3 + 9 * x) *
      ∑' k : ℕ, (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) * (√(1 + |t|) / (1 + t ^ 2)) := by
    funext t
    unfold matrixLinearDef_164
    rw [tsum_mul_left, tsum_mul_right]
    ring
  rw [this]
  exact integrable_abs_eq_lem_4.const_mul _

private lemma has_sum_log_eq_lem_2 (x : ℝ) (r : ℕ) (t : ℝ) :
    HasSum (fun k => artinGaloisDef_540 x r k t) ((logDeriv Gammaℝ (2 + t * I + r) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2) * integralDef_8 x (2 + t * I)) := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : 0 < (2 + t * I + (r : ℂ)).re := by
    have h_eq_hyp_2206 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp
    linarith
  exact (ConvexMeasureNs46.has_sum_log_eq_lem _ core_arithmetic_eq_of_has_deriv_lem_2).mul_right _

private lemma convex_measure_eq_lem_5958 (x : ℝ) (r : ℕ) (t : ℝ) :
    logDeriv Gammaℝ (2 + t * I + r) * integralDef_8 x (2 + t * I) = ∑' k, artinGaloisDef_540 x r k t -
      ((Real.log Real.pi : ℂ) / 2 + (Real.eulerMascheroniConstant : ℂ) / 2) * integralDef_8 x (2 + t * I) := by
  rw [(has_sum_log_eq_lem_2 x r t).tsum_eq]
  ring

private lemma integrable_sum_eq_lem_4 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t => ∑' k, artinGaloisDef_540 x r k t) := by
  refine Integrable.mono' (integrable_abs_sum_eq_lem x) ?_ (ae_of_all _ fun t => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, artinGaloisDef_540 x r k t)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (integrable_eq_lem_186 x hx r k).1)
      (ae_of_all _ fun t => (has_sum_log_eq_lem_2 x r t).summable.hasSum.tendsto_sum_nat)
  · have hs : Summable (fun k => ‖artinGaloisDef_540 x r k t‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => norm_le_lem_710 x hx r hr k t)
        (integrable_sum_eq_lem x t)
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun k => norm_le_lem_710 x hx r hr k t) hs (integrable_sum_eq_lem x t))

theorem integrable_eq_lem_36 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t : ℝ => logDeriv Gammaℝ (2 + t * I + r) * integralDef_8 x (2 + t * I)) := by
  simp_rw [convex_measure_eq_lem_5958 x r]
  exact (integrable_sum_eq_lem_4 x hx r hr).sub ((integrable_measurable_eq_lem_2 x hx).const_mul _)

theorem convex_measure_prop_of_sum_integral_lem (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    ∫ t : ℝ, logDeriv Gammaℝ (2 + t * I + r) * integralDef_8 x (2 + t * I) =
      -(2 * Real.pi) * ∑' k : ℕ, integralDef_8 x (-(2 * (k : ℂ) + r)) := by
  simp_rw [convex_measure_eq_lem_5958 x r]
  rw [integral_sub (integrable_sum_eq_lem_4 x hx r hr) ((integrable_measurable_eq_lem_2 x hx).const_mul _),
    integral_const_mul, convex_measure_eq_zero_of_integral_lem_2 x hx, mul_zero, sub_zero]
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (fun k t => matrixLinearDef_164 x k t)
    (fun k => (integrable_eq_lem_186 x hx r k).1)
    (fun k => ae_of_all _ fun t => norm_le_lem_710 x hx r hr k t)
    (ae_of_all _ fun t => integrable_sum_eq_lem x t) (integrable_abs_sum_eq_lem x)
    (ae_of_all _ fun t => (has_sum_log_eq_lem_2 x r t).summable.hasSum)
  simp_rw [integral_eq_lem_312 x hx r] at h
  exact h.unique (((norm_eq_lem_462 x hx r hr).of_norm).hasSum.mul_left _)

end ConvexMeasureNs42
end Core
end Deduction
