import Proofs.MatrixLinear.LMatrixLinear406
import Proofs.CoreArithmetic.LPolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : PolynomialRingsNs280} {y b : IsPolynomialRingsEqPred490 D.n ℝ} {w : IsPolynomialRingsEqPred490 D.n ℂ}

theorem core_arithmetic_iff_lem_386 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ w = w ↔ D.artinGaloisDef_152 y *ᵥ w = I • w := ⟨fun e => by
  have := CoreArithmeticNs3786.wt (core_arithmetic_eq_lem_23454 h) (v := w) (core_arithmetic_iff_lem_1020 D y ▸ e :)
  rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, ← PolynomialRingsNs280.artinGaloisDef_152] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.artinGaloisDef_152 y *ᵥ w, fun e => (matrix_linear_eq_zero_lem_1088 e).2⟩
theorem core_arithmetic_eq_lem_13404 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (e : D.pm y *ᵥ w = w) : D.artinGaloisDef_152 y *ᵥ w = -I • w := by
  have : IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y) *ᵥ D.pm y *ᵥ w = D.pm y *ᵥ w := by rw [mulVec_mulVec, core_arithmetic_eq_lem_25652, core_arithmetic_eq_lem_1734 (core_arithmetic_eq_lem_23454 h)]
  rw [e, IsPolyCoeffNatDegNeZeroPred, smul_mulVec, ← PolynomialRingsNs280.artinGaloisDef_152] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.artinGaloisDef_152 y *ᵥ w
theorem core_arithmetic_exists_lem_258 (e : D.artinGaloisDef_152 y *ᵥ w = -I • w) : MatrixLinearNs2128 D.L y (fun i => (w i).re) ∧ Lie.IsMvpolyPolyMvpolyLePred2 D.L y (fun i => (w i).re) = w := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = mvpoly_poly_eq_lem_10 u + I • mvpoly_poly_eq_lem_10 v := ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by
    simp [mvpoly_poly_eq_lem_10, mul_comm I]⟩
  rw [mulVec_add, mulVec_smul, matrix_linear_mem_lem_1208, matrix_linear_mem_lem_1208] at e
  have a : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [mvpoly_poly_eq_lem_10] using congrArg re (congrFun e i)
  have c : ad D.L ℝ y *ᵥ v = -u := funext fun i => by simpa [mvpoly_poly_eq_lem_10] using congrArg im (congrFun e i)
  rw [show (fun i => ((mvpoly_poly_eq_lem_10 u + I • mvpoly_poly_eq_lem_10 v) i).re) = u from funext fun i => by simp [mvpoly_poly_eq_lem_10], matrix_linear_iff_lem_1210, Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, a]
  exact ⟨c, rfl⟩

end PureShimura.L
