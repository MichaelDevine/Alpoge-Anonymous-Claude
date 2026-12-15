import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248
import Proofs.MatrixLinear.PolynomialRingsNs2078ProdLe162
import Proofs.MatrixLinear.CoreArithmeticNs3312MatrixLinearNs2122

set_option autoImplicit false
namespace MixedShimura.MatrixLinearNs6.PolynomialRingsNs2078
open Matrix Complex

theorem core_arithmetic_eq_lem_19784 : IsMatrixDetEqPred := fun _ _ => det_eq_lem_104
theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : IsAbsNeZeroPred40 := fun g M => by
  obtain ⟨C, c0, h⟩ := OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312.norm_le_lem_378 g
  refine ⟨C ^ g, g, fun τ t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩
  have := h τ (1 + ∑ i, ∑ j, |MatrixLinearNs2372.artinGaloisDef_132 τ i j|) (fun i => (((c i : ℕ) : ℚ) / M : ℚ)) (le_add_of_nonneg_right (by positivity))
    (convexMeasureDef_116 t.2 (by positivity) (by
      rw [Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le zero_le_one (le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_))
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)))
  rw [← mul_pow]
  simpa only [OptimalSubvarieties.IsArtinGaloisLePred46, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124, MatrixLinearNs2372.mvpolyPolyDef_720, ofReal_ratCast] using this

end MixedShimura.MatrixLinearNs6.PolynomialRingsNs2078
