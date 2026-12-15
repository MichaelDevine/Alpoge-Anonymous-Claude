import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.MatrixLinear.MatrixLinearNs1352WittSubspaceEq
import Proofs.MatrixLinear.MatrixLinearNs1600TendstoEq400
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open PureShimura.CoreArithmeticNs1734 MatrixLinearNs1600

theorem IsMvpolyPolySumEqZeroPred (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsPolynomialRingsExistsPred68 := fun p e m => by
  obtain ⟨-, -, pd, -, -, -, matrixLinearDef_666, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  have hp : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 e.v.hp.1.one_lt
  have h0 := (inv_pos.2 (one_pos.trans p1)).trans_eq hp.symm
  have h1 := hp.trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨matrix_linear_prop_of_mvpoly_poly_lem_276 e.matrixDetDef_36 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => MatrixLinearNs1352.convex_measure_exists_of_measurable_lem_2 c) fun _ _ _ _ _ c _ _ => MatrixLinearNs1352.inj_eq_of_mvpoly_poly_lem c,
    polynomial_rings_eq_of_mvpoly_poly_lem_288 e.matrixDetDef_36 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => MatrixLinearNs1352.convex_measure_exists_of_measurable_lem_2 c) (fun _ _ _ _ _ c _ _ => MatrixLinearNs1352.inj_eq_of_mvpoly_poly_lem c) e.ι matrixLinearDef_666,
    fun G ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 A ρ B constantZero r1 r2 d h => ideal_lt_lem_4 e.matrixDetDef_36 pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => MatrixLinearNs1352.convex_measure_exists_of_measurable_lem_2 c) (fun _ _ _ _ _ c _ _ => MatrixLinearNs1352.inj_eq_of_mvpoly_poly_lem c)
      e.v.sum_le_lem_288 (fun _ c => MatrixLinearNs1352.matrix_linear_prop_of_ideal_lem_24 c) G ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 A ρ B constantZero (by rwa [hp]) r2 d ?_⟩
  rwa [hp, Real.inv_rpow p.cast_nonneg, ← Real.rpow_neg p.cast_nonneg]
end PureShimura.CoreArithmeticNs1968
