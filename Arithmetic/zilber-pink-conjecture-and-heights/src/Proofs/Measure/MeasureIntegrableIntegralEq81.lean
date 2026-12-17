import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Measure.MeasureIntegralComplexEq13
import Proofs.Measure.MeasureComplexFilterEq2
import Proofs.Measure.MeasurableMeasureIntegrableEqZero10
import Proofs.Measure.MeasureComplexFilterEq3
import Proofs.Measure.MeasureComplexDerivEq

namespace AuxNs288
namespace Core
namespace AuxNs147

open Complex Filter Topology MeasureTheory

private lemma aux_eq_lem_7693 (a : ℝ) (ha : 0 ≤ a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private noncomputable def aux_sym_7642 (r k : ℕ) (t : ℝ) : ℂ :=
  (1 / ((k : ℂ) + 1) - 2 / (2 * (k : ℂ) + (2 + t * I + r))) / 2

private noncomputable def aux_sym_3610 (x : ℝ) (r k : ℕ) (t : ℝ) : ℂ :=
  aux_sym_7642 r k t * integralComplexDef_3 x (2 + t * I)

private noncomputable def aux_sym_1120 (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (x ^ 3 + 9 * x) * ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * (√(1 + |t|) / (1 + t ^ 2)))

private lemma norm_le_lem_138 (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖aux_sym_7642 r k t‖ ≤ (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|) := by
  set z : ℂ := 2 * (k : ℂ) + (2 + t * I + r) with hz
  have aux_sym_8919 : z.re = 2 * (k : ℝ) + 2 + r := by simp [hz]; ring
  have aux_sym_6739 : z.im = t := by simp [hz]
  have h_step_20869 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_12771 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have h_step_18726 : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [aux_sym_8919] at this
    simp at this
    linarith
  have aux_sym_6142 : (k : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have heq : aux_sym_7642 r k t = ((r : ℂ) + t * I) / (2 * ((k : ℂ) + 1) * z) := by
    unfold aux_sym_7642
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
    rw [Complex.sq_norm, Complex.normSq_apply, aux_sym_8919, aux_sym_6739]; ring
  rw [heq, norm_div, norm_mul, norm_mul, hnk, Complex.norm_two,
    aux_eq_lem_7693 _ (by positivity)]
  set a : ℝ := (k : ℝ) + 1 with ha
  set u : ℝ := |t| with hu
  have aux_sym_4153 : 1 ≤ a := by rw [ha]; linarith
  have hu0 : 0 ≤ u := abs_nonneg t
  have aux_sym_4050 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  set p : ℝ := √(1 + u) with hp
  set q : ℝ := √a with hq
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have aux_sym_5010 : q ^ 2 = a := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  have aux_sym_2439 : 0 < q := Real.sqrt_pos.mpr (by linarith)
  have aux_sym_1930 : 0 < ‖z‖ := norm_pos_iff.mpr h_step_18726
  have hnorm : 0 ≤ ‖(r : ℂ) + t * I‖ := norm_nonneg _
  have hpq : p * q ≤ 2 * ‖z‖ := by
    have h1 : (p * q) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow, hp2, aux_sym_5010, hn2, aux_sym_4050]
      nlinarith [sq_nonneg (u - a)]
    nlinarith [mul_pos hp0 aux_sym_2439]
  rw [div_le_iff₀ (by positivity)]
  calc ‖(r : ℂ) + t * I‖ ≤ p ^ 2 := by rw [hp2]; exact hnum
    _ ≤ (a * q)⁻¹ * p * (2 * a * ‖z‖) := by
      rw [show (a * q)⁻¹ * p * (2 * a * ‖z‖) = p * (2 * ‖z‖) / q by field_simp]
      rw [le_div_iff₀ aux_sym_2439]
      nlinarith [mul_le_mul_of_nonneg_left hpq hp0.le]

private lemma integrable_lem_25 : Integrable (fun t : ℝ => √(1 + |t|) / (1 + t ^ 2)) := by
  refine Integrable.mono' (g := fun t : ℝ => 2 * (1 + ‖t‖) ^ (-((3 : ℝ) / 2)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul 2)
    ((Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)).aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs t, Real.rpow_neg (by positivity), aux_eq_lem_7693 _ (by positivity),
    Real.norm_of_nonneg (by positivity)]
  set u : ℝ := |t| with hu
  have hu0 : 0 ≤ u := abs_nonneg t
  have aux_sym_4050 : t ^ 2 = u ^ 2 := by rw [hu, sq_abs]
  rw [aux_sym_4050]
  set p : ℝ := √(1 + u) with hp
  have hp2 : p ^ 2 = 1 + u := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u - 1)]

private lemma complex_eq_lem_119 (x : ℝ) (r k : ℕ) (t : ℝ) :
    aux_sym_3610 x r k t = (1 / (2 * ((k : ℂ) + 1))) * integralComplexDef_3 x (2 + t * I) -
      integralComplexDef_3 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := by
  have h1 : (2 : ℂ) + t * I - (-(2 * (k : ℂ) + r)) = 2 * (k : ℂ) + (2 + t * I + r) := by ring
  rw [h1, show (1 : ℂ) / (2 * ((k : ℂ) + 1)) = 1 / ((k : ℂ) + 1) / 2 by rw [div_div, mul_comm]]
  unfold aux_sym_3610 aux_sym_7642
  ring

private lemma complex_lt_lem_12 (r k : ℕ) : (-(2 * (k : ℂ) + r)).re < 2 := by
  have h_step_20869 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_12771 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  simp
  linarith

private lemma integrable_lem_77 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) : Integrable (aux_sym_3610 x r k) := by
  have : aux_sym_3610 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * integralComplexDef_3 x (2 + t * I) -
      integralComplexDef_3 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (complex_eq_lem_119 x r k)
  rw [this]
  exact ((integrable_lem_20 x hx).const_mul _).sub
    (integrable_of_complex_lem_2 x hx _ (complex_lt_lem_12 r k))

private lemma integral_complex_eq_lem_13 (x : ℝ) (hx : 2 ≤ x) (r k : ℕ) :
    ∫ t, aux_sym_3610 x r k t = -(2 * Real.pi) * integralComplexDef_3 x (-(2 * (k : ℂ) + r)) := by
  have : aux_sym_3610 x r k = fun t : ℝ => (1 / (2 * ((k : ℂ) + 1))) * integralComplexDef_3 x (2 + t * I) -
      integralComplexDef_3 x (2 + t * I) / (2 + t * I - (-(2 * (k : ℂ) + r))) := funext (complex_eq_lem_119 x r k)
  rw [this, integral_sub ((integrable_lem_20 x hx).const_mul _)
    (integrable_of_complex_lem_2 x hx _ (complex_lt_lem_12 r k)), integral_const_mul,
    integral_eq_zero_lem_11 x hx, integral_eq_of_complex_lem_10 x hx _ (complex_lt_lem_12 r k)]
  ring

private lemma norm_le_lem_175 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) (t : ℝ) :
    ‖aux_sym_3610 x r k t‖ ≤ aux_sym_1120 x k t := by
  unfold aux_sym_3610 aux_sym_1120
  calc ‖aux_sym_7642 r k t * integralComplexDef_3 x (2 + t * I)‖ = ‖aux_sym_7642 r k t‖ * ‖integralComplexDef_3 x (2 + t * I)‖ := norm_mul _ _
    _ ≤ ((((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ * √(1 + |t|)) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) :=
      mul_le_mul (norm_le_lem_138 r hr k t) (norm_le_lem_118 x hx t) (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

private lemma aux_lem_29391 :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma aux_lem_8962 (x : ℝ) (t : ℝ) : Summable (fun k => aux_sym_1120 x k t) := by
  unfold aux_sym_1120
  exact (aux_lem_29391.mul_right _).mul_left _

private lemma integrable_sum_lem (x : ℝ) : Integrable (fun t => ∑' k, aux_sym_1120 x k t) := by
  have : (fun t => ∑' k, aux_sym_1120 x k t) = fun t => ((x ^ 3 + 9 * x) *
      ∑' k : ℕ, (((k : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹) * (√(1 + |t|) / (1 + t ^ 2)) := by
    funext t
    unfold aux_sym_1120
    rw [tsum_mul_left, tsum_mul_right]
    ring
  rw [this]
  exact integrable_lem_25.const_mul _

private lemma complex_log_lem_7 (x : ℝ) (r : ℕ) (t : ℝ) :
    HasSum (fun k => aux_sym_3610 x r k t) ((logDeriv Gammaℝ (2 + t * I + r) + (Real.log Real.pi : ℂ) / 2 +
      (Real.eulerMascheroniConstant : ℂ) / 2) * integralComplexDef_3 x (2 + t * I)) := by
  have aux_sym_8919 : 0 < (2 + t * I + (r : ℂ)).re := by
    have h_step_12771 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    simp
    linarith
  exact (AuxNs198.complex_log_lem_6 _ aux_sym_8919).mul_right _

private lemma aux_lem_26130 (x : ℝ) (r : ℕ) (t : ℝ) :
    logDeriv Gammaℝ (2 + t * I + r) * integralComplexDef_3 x (2 + t * I) = ∑' k, aux_sym_3610 x r k t -
      ((Real.log Real.pi : ℂ) / 2 + (Real.eulerMascheroniConstant : ℂ) / 2) * integralComplexDef_3 x (2 + t * I) := by
  rw [(complex_log_lem_7 x r t).tsum_eq]
  ring

private lemma integrable_sum_lem_2 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t => ∑' k, aux_sym_3610 x r k t) := by
  refine Integrable.mono' (integrable_sum_lem x) ?_ (ae_of_all _ fun t => ?_)
  · exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, aux_sym_3610 x r k t)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (integrable_lem_77 x hx r k).1)
      (ae_of_all _ fun t => (complex_log_lem_7 x r t).summable.hasSum.tendsto_sum_nat)
  · have hs : Summable (fun k => ‖aux_sym_3610 x r k t‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => norm_le_lem_175 x hx r hr k t)
        (aux_lem_8962 x t)
    exact (norm_tsum_le_tsum_norm hs).trans
      (Summable.tsum_le_tsum (fun k => norm_le_lem_175 x hx r hr k t) hs (aux_lem_8962 x t))

theorem integrable_lem_14 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Integrable (fun t : ℝ => logDeriv Gammaℝ (2 + t * I + r) * integralComplexDef_3 x (2 + t * I)) := by
  simp_rw [aux_lem_26130 x r]
  exact (integrable_sum_lem_2 x hx r hr).sub ((integrable_lem_20 x hx).const_mul _)

theorem integral_complex_lem_29 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    ∫ t : ℝ, logDeriv Gammaℝ (2 + t * I + r) * integralComplexDef_3 x (2 + t * I) =
      -(2 * Real.pi) * ∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ) + r)) := by
  simp_rw [aux_lem_26130 x r]
  rw [integral_sub (integrable_sum_lem_2 x hx r hr) ((integrable_lem_20 x hx).const_mul _),
    integral_const_mul, integral_eq_zero_lem_11 x hx, mul_zero, sub_zero]
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (fun k t => aux_sym_1120 x k t)
    (fun k => (integrable_lem_77 x hx r k).1)
    (fun k => ae_of_all _ fun t => norm_le_lem_175 x hx r hr k t)
    (ae_of_all _ fun t => aux_lem_8962 x t) (integrable_sum_lem x)
    (ae_of_all _ fun t => (complex_log_lem_7 x r t).summable.hasSum)
  simp_rw [integral_complex_eq_lem_13 x hx r] at h
  exact h.unique (((complex_norm_lem_15 x hx r hr).of_norm).hasSum.mul_left _)

end AuxNs147
end Core
end AuxNs288
