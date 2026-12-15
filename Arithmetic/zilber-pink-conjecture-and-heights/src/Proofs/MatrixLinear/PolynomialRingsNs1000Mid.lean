import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.MatrixLinearNs2232
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open NormedSpace (exp)

theorem mid : IsComplexAnalyticExistsPred62 := fun D U y₁ h y hy => by
  obtain ⟨Y, m, p, rfl⟩ := matrix_linear_exists_of_submodule_lem_46 h.1 (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_mem_of_submodule_lem_232 h.2.2) hy.1 hy.2
  have h1 := matrix_linear_mem_lem_2604 h.1
  have s2 := matrix_linear_eq_lem_4560 h1.1
  have matrix_linear_eq_lem_2540 : ∀ Z, MatrixLinearNs2128 D.L y₁ Z → matrixDef_210 D.L y₁ * exp (ad D.L ℝ Z) = exp (-ad D.L ℝ Z) * matrixDef_210 D.L y₁ := fun Z q =>
    calc _ = matrixDef_210 D.L y₁ * (exp (ad D.L ℝ Z) * matrixDef_210 D.L y₁) * matrixDef_210 D.L y₁ := by rw [mul_assoc, mul_assoc, s2, mul_one]
      _ = _ := by rw [(q.ex h1).2.1, ← mul_assoc, s2, one_mul]
  have mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D (matrixDef_210 D.L y₁) := ⟨⟨isUnit_det_of_right_inverse s2, matrix_linear_eq_lem_8440 h1.1⟩, fun x hx => by
    obtain ⟨Z, -, q, rfl⟩ := matrix_linear_exists_of_submodule_lem_46 (V := ⊤) h.1 (fun _ _ _ _ => trivial) (fun _ _ => trivial) hx trivial
    rw [mulVec_mulVec, matrix_linear_eq_lem_2540 Z q, ← mulVec_mulVec, matrix_eq_lem_2460, ← matrix_linear_eq_lem_11984]
    exact cont_mem_lem_18 _ h.1⟩
  have IsMvpolyPolyCoeffNeZeroPred := det_eq_lem_216 (det_mem_lem_16 D Y) mvpoly_poly_tot_deg_exists_lem_18
  refine ⟨_, IsMvpolyPolyCoeffNeZeroPred, ?_, by rw [← mulVec_mulVec, matrix_eq_lem_2460], fun x hx => ⟨IsMvpolyPolyCoeffNeZeroPred.2 x hx.1, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (matrixDef_210 D.L y₁), matrix_linear_eq_lem_2540 Y p, mul_assoc, s2, mul_one, core_arithmetic_eq_lem_19690]
  have a : matrixDef_210 D.L y₁ *ᵥ x - y₁ ∈ matrixLinearDef_666 U := by
    have e : matrixDef_210 D.L y₁ *ᵥ x - y₁ = matrixDef_210 D.L y₁ *ᵥ (x - y₁) := by rw [mulVec_sub, matrix_eq_lem_2460]
    rw [e, matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem hx.2 (Submodule.smul_mem _ _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 _ hx.2)))
  have b : ad D.L ℝ Y *ᵥ matrixDef_210 D.L y₁ *ᵥ x ∈ matrixLinearDef_666 U := by
    rw [← sub_add_cancel (matrixDef_210 D.L y₁ *ᵥ x) y₁, mulVec_add]
    exact add_mem (matrix_linear_iff_lem_510 h.2.1 Y m _ a) (matrix_linear_mem_lem_278 h m)
  rw [← mulVec_mulVec, ← sub_add_sub_cancel _ (matrixDef_210 D.L y₁ *ᵥ x)]
  exact add_mem (polynomial_rings_le_lem_380 (matrix_linear_iff_lem_510 h.2.1 Y m) b) a

end PureShimura.Z.PolynomialRingsNs1000
