import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : PolynomialRingsNs280} {y b : IsPolynomialRingsEqPred490 D.n ℝ} {w : IsPolynomialRingsEqPred490 D.n ℂ}

theorem core_arithmetic_eq_lem_18636 : N.IsSumLtPred2 := fun D ι _ e t y h o' mvpolyPolyIdealDef_138 => by
  have p := matrix_linear_mem_lem_2604 h
  have o : MatrixLinearNs2470 D.L y e := ⟨o'.polynomialRingsDef_124, o'.IsCombinatoricsGraphLtPred14, o'.sl2⟩
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 p) ((matrix_linear_eq_lem_6326 (e := e) p fun i => Real.log (t i)).sym p)
  have a := o.matrix_linear_exists_lem_20 p _ c Real.exp
  have q := matrix_linear_eq_lem_1478 (matrix_linear_prop_lem_1664 p (matrix_linear_eq_lem_6326 p _) (matrix_linear_eq_lem_6326 p fun i => -(t i - 1)) (o.complexAnalyticDef_2 p (fun i => Real.log (t i)) _))
  have m := cont_mem_lem_18 (CoreArithmeticNs1650 D.L y e fun i => Real.log (t i)) h
  simp only [← (complex_analytic_eq_lem_660 c).1, Real.exp_neg, Real.exp_log (mvpolyPolyIdealDef_138 _), Real.exp_zero, one_smul] at a
  have a' : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • N.mvpolyPolyDef_720 D y *ᵥ e i) = exp (ad D.L ℝ (CoreArithmeticNs1650 D.L y e fun i => Real.log (t i))) *ᵥ y := by
    rw [a, sumDef_200, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.mvpolyPolyDef_720 D y = matrixDef_210 D.L y from rfl]; module)
  have n1 : ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ y = -CoreArithmeticNs1650 D.L y e fun i => -(t i - 1) := by
    rw [sum_mem_lem_2116, sum_mulVec, CoreArithmeticNs1650, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := o.IsCombinatoricsGraphLtPred14 i
    rw [matrix_eq_lem_1910, mulVec_sub, mulVec_sum, sum_eq_single i (fun j _ d => by rw [mulVec_add, (o.polynomialRingsDef_124 i j).1, (o.polynomialRingsDef_124 i j).2 d.symm, add_zero])
      (by simp), mulVec_add, (o.polynomialRingsDef_124 i i).1, zero_add, neg_eq_zero, sub_eq_zero] at this
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, this, sumDef]; module
  have polynomial_rings_not_lem_24 := congrArg (matrixLinearDef_406 _) (show exp (ad D.L ℝ (CoreArithmeticNs1650 D.L y e fun i => Real.log (t i))) *ᵥ y - y + (2 : ℝ)⁻¹ •
      ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ -(CoreArithmeticNs1650 D.L y e fun i => -(t i - 1)) =
      ad D.L ℝ (exp (ad D.L ℝ (CoreArithmeticNs1650 D.L y e fun i => Real.log (t i))) *ᵥ y) *ᵥ CoreArithmeticNs1650 D.L y e fun i => -(t i - 1) by
    nth_rw 1 [← a']
    rw [mulVec_neg, ← matrix_eq_lem_1910, matrix_eq_lem_1910 (exp _ *ᵥ y), a, add_sub_cancel_left]
    simp only [mulVec_add, mulVec_sum, mulVec_smul, o.matrix_linear_mem_lem_16, o.coreArithmeticDef_20 p, o.tensorLiouvilleDef_12 p, zero_smul, zero_add, smul_sum, ← sum_add_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show N.mvpolyPolyDef_720 D y = matrixDef_210 D.L y from rfl]
    linear_combination (norm := module) mul_inv_cancel₀ (mvpolyPolyIdealDef_138 i).ne' • matrixDef_210 D.L y *ᵥ e i)
  rw [a']
  refine ⟨m, ?_⟩
  convert (matrix_linear_eq_zero_lem_1088 q).2 <;>
  · rw [PolynomialRingsNs280.e2, matrix_linear_eq_zero_lem_1314, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_pow, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec,
      one_mulVec, ← PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_mem_lem_1208, matrix_linear_mem_lem_1208, n1, I_sq]
    simp only [matrix_linear_eq_lem_11858, ← polynomial_rings_not_lem_24, map_add, map_sub, map_smul, map_neg, ← Complex.coe_smul]
    push_cast
    module

end PureShimura.L
