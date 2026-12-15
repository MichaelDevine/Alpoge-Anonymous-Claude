import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace CoreArithmeticNs3776

open scoped ComplexConjugate
open Hyperbolic (Space2 matrixNormSumDef derivDef_60)

theorem abelian_heights_le_lem_48 (X U V t : ℝ) (ht : 0 < t) (h_ne_zero_hyp_1680 : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : X ^ 2 ≤ U * V) : 2 * X ≤ t * U + t⁻¹ * V := by
  have key : 2 * t * X ≤ t ^ 2 * U + V := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ t ^ 2 * U + V := by positivity
    have h1 : (t ^ 2 * U + V) ^ 2 < (2 * t * X) ^ 2 := by
      exact pow_lt_pow_left₀ hc h0 (by norm_num)
    nlinarith [sq_nonneg (t ^ 2 * U - V), mul_pos ht ht]
  have e : t * U + t⁻¹ * V = (t ^ 2 * U + V) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  linarith

theorem convex_measure_eq_zero_lem_980 {n : ℕ} (v a : Space2 n) (r : ℝ) :
    mvpoly_poly_eq_lem_28 v (r • a) = (r : ℂ) * mvpoly_poly_eq_lem_28 v a := by
  unfold mvpoly_poly_eq_lem_28
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem polynomial_rings_le_lem_1180 {n : ℕ} (v : Space2 n) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_sum_le_lem_114 {n : ℕ} (v a : Space2 n) : ‖mvpoly_poly_eq_lem_28 v a‖ ^ 2 ≤ matrixNormSumDef v * matrixNormSumDef a := by
  have h1 : ‖mvpoly_poly_eq_lem_28 v a‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ := by
    unfold mvpoly_poly_eq_lem_28
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖a j‖)
  calc ‖mvpoly_poly_eq_lem_28 v a‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ matrixNormSumDef v * matrixNormSumDef a := h2

theorem norm_le_lem_458 (b r : ℂ) : (b * conj r).re ≤ ‖b‖ * ‖r‖ :=
  (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_conj]))

end CoreArithmeticNs3776

theorem CoreArithmeticNs3776 : WittSubspaceNs850 := by
  intro h_step_hyp_27568 n τ ψ y v a b F A L f t ε ht hε hF hτ hL hf
  open CoreArithmeticNs3776 in
  have hE : 0 < Real.exp (-ψ y) := Real.exp_pos _
  have h_step_hyp_48128 : Real.exp (-ψ y) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
  have matrix_linear_eq_lem_5150 : Real.exp (ψ y) = (Real.exp (-ψ y))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h_step_hyp_18170 : ‖mvpoly_poly_eq_lem_28 v (Real.exp (-ψ y) • a)‖ = Real.exp (-ψ y) * ‖mvpoly_poly_eq_lem_28 v a‖ := by
    rw [Arithmetic2.MilnorWood.CoreArithmeticNs144.CoreArithmeticNs3776.convex_measure_eq_zero_lem_980, norm_mul, Complex.norm_of_nonneg hE.le]
  have hΛ : τ y * L ≤ τ y * Hyperbolic.derivDef_60 ψ y a := mul_le_mul_of_nonneg_left hL hτ
  set E := Real.exp (-ψ y) with h_step_hyp_46612
  set Λ := Hyperbolic.derivDef_60 ψ y a
  set lt := Hyperbolic.derivDef_60 τ y a
  set r := diffDerivDef τ y a
  set P := mvpoly_poly_eq_lem_28 v a
  refine ⟨fun hA hQ hP => ?_, fun hlt h_le_hyp_1948 => ?_⟩
  · set Q := τ y * L - lt - ‖r‖ ^ 2 / A with h_step_hyp_55996
    have core_arithmetic_eq_of_has_deriv_lem_2 := Arithmetic2.MilnorWood.CoreArithmeticNs144.CoreArithmeticNs3776.norm_le_lem_458 b r
    have h_step_hyp_10702 : 2 * (‖b‖ * ‖r‖) ≤ A * ‖b‖ ^ 2 * E⁻¹ + ‖r‖ ^ 2 * E / A := by
      rw [← div_eq_mul_inv, div_add_div _ _ hE.ne' hA.ne', le_div_iff₀ (mul_pos hE hA)]
      nlinarith [sq_nonneg (A * ‖b‖ - E * ‖r‖)]
    have hsum : defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) =
        (τ y * Λ - lt) * E + A * ‖b‖ ^ 2 * E⁻¹ - 2 * (b * (starRingEnd ℂ) r).re := by
      unfold defect
      rw [matrix_linear_eq_lem_5150]
      ring
    have hD : Q * E ≤ defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) := by
      rw [hsum]
      have e1 : Q * E = (τ y * L - lt) * E - ‖r‖ ^ 2 * E / A := by
        rw [h_step_hyp_55996]; ring
      rw [e1]
      nlinarith
    have h_eq_hyp_1298 : 0 ≤ F * Q := mul_nonneg hF hQ
    have hX : (E * ‖P‖) ^ 2 ≤ (F * Real.exp (-f)) * (Q * E) := by
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (F * Q * E) * E := by ring
        _ ≤ (F * Q * E) * Real.exp (-f) :=
          mul_le_mul_of_nonneg_left h_step_hyp_48128 (mul_nonneg h_eq_hyp_1298 hE.le)
        _ = (F * Real.exp (-f)) * (Q * E) := by ring
    have h2 := Arithmetic2.MilnorWood.CoreArithmeticNs144.CoreArithmeticNs3776.abelian_heights_le_lem_48
      (E * ‖P‖) (F * Real.exp (-f)) (Q * E) t ht
      (by positivity) (by positivity) (mul_nonneg hQ hE.le) hX
    rw [h_step_hyp_18170]
    have h3 : t⁻¹ * (Q * E) ≤
        t⁻¹ * (defect τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y))) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 ht.le)
    linarith
  · have hd : defect τ ψ y a 0 = (τ y * Λ - lt) * E := by
      unfold defect
      simp
      rfl
    have ha := Arithmetic2.MilnorWood.CoreArithmeticNs144.CoreArithmeticNs3776.polynomial_rings_le_lem_1180 a
    have core_arithmetic_eq_lem_15176 := Arithmetic2.MilnorWood.CoreArithmeticNs144.CoreArithmeticNs3776.polynomial_rings_le_lem_1180 v
    have hpos : 0 ≤ (τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic.matrixNormSumDef a * E := by
      have : 0 ≤ τ y * Λ - lt + ε ^ 2 * Hyperbolic.matrixNormSumDef a := by linarith
      nlinarith
    have hX : (E * ‖P‖) ^ 2 ≤
        (ε * Hyperbolic.matrixNormSumDef a * E) * (ε * Hyperbolic.matrixNormSumDef v * Real.exp (-f)) := by
      have hcs := Arithmetic2.MilnorWood.CoreArithmeticNs144.CoreArithmeticNs3776.norm_sum_le_lem_114 v a
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (Hyperbolic.matrixNormSumDef v * Hyperbolic.matrixNormSumDef a) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (Hyperbolic.matrixNormSumDef a * Hyperbolic.matrixNormSumDef v * E) * E := by ring
        _ ≤ (Hyperbolic.matrixNormSumDef a * Hyperbolic.matrixNormSumDef v * E) * (ε ^ 2 * Real.exp (-f)) :=
          mul_le_mul_of_nonneg_left h_le_hyp_1948 (by positivity)
        _ = (ε * Hyperbolic.matrixNormSumDef a * E) * (ε * Hyperbolic.matrixNormSumDef v * Real.exp (-f)) := by ring
    have h2 := Arithmetic2.MilnorWood.CoreArithmeticNs144.CoreArithmeticNs3776.abelian_heights_le_lem_48
      (E * ‖P‖) (ε * Hyperbolic.matrixNormSumDef a * E) (ε * Hyperbolic.matrixNormSumDef v * Real.exp (-f)) 1 one_pos
      (by positivity) (by positivity) (by positivity) hX
    rw [h_step_hyp_18170, hd]
    have h3 : 0 ≤ t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic.matrixNormSumDef a * E) :=
      mul_nonneg (inv_nonneg.2 ht.le) hpos
    have e : t⁻¹ * ((τ y * Λ - lt) * E) + (t⁻¹ * ε ^ 2 + ε) * (Hyperbolic.matrixNormSumDef a * E) +
        ε * (Hyperbolic.matrixNormSumDef v * Real.exp (-f)) =
        t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic.matrixNormSumDef a * E) +
        ε * Hyperbolic.matrixNormSumDef a * E + ε * Hyperbolic.matrixNormSumDef v * Real.exp (-f) := by ring
    rw [e]
    simp only [one_mul, inv_one] at h2
    linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs144
