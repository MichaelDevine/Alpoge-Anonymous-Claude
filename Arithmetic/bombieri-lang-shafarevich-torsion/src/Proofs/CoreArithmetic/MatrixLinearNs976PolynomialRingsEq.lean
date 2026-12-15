import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.MatrixLinearNs976PolynomialRingsNs402

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs976
open Filter SmoothHypersurfaces.EffectiveForm

theorem polynomial_rings_eq_lem_4332 : UniformPoints2.IsPolynomialRingsExistsPred454 := by
  intro E K _ _ Ω _ _ h matrixLinearDef_900 b m p c τ u f ⟨p0, p1, p2, core_arithmetic_ne_zero_lem_70, fr, linear_recurrence_eq_lem_96, t0, v, r, IsNormLePred22⟩
  classical
  obtain ⟨ψ, a⟩ := polynomial_rings_prop_lem_1118 h
  obtain ⟨S, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩, z, o, h_le_hyp_9824, core_arithmetic_exists_lem_160⟩ := (((a.ncard_supp_eq_zero_of_lin_indep_lem fr).and ((a.matrix_linear_ne_zero_of_matrix_lem_2 linear_recurrence_eq_lem_96).and ((eventually_all.2 fun i => a.matrix_linear_ne_zero_of_matrix_lem_2 (t0 i)).and
    ((eventually_all.2 fun j => (a.matrix_linear_ne_zero_of_matrix_lem_2 (r j).1).and (a.matrix_linear_eq_lem_128 (u j) (v j))).and ((eventually_all.2 fun j => eventually_all.2 fun i => a.matrix_linear_exists_of_poly_lem ((r j).2 i)).and
      (a.polynomial_rings_iff_lem_290 IsNormLePred22)))))).and (a.mvpoly_poly_eq_lem_20.and (a.mvpoly_poly_eq_lem.and ((eventually_all.2 fun j => (a.core_arithmetic_eq_lem_300 (matrix_linear_eq_lem_128 (u j) (v j) ^ m) f).and (a.pow (matrix_linear_eq_lem_128 (u j) (v j)) m)).and
        (eventually_all.2 fun j => eventually_all.2 fun k => a.matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_eq_lem_128 (u j) (v j) ^ m / f) τ (u j) 1 k))))).exists
  refine matrixLinearDef_900 b m p c (fun i => ψ S (τ i)) (fun j i => ψ S (u j i)) (ψ S f) ⟨p0, p1, p2, core_arithmetic_ne_zero_lem_70, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, fun j i i' => ψ S (v j i i'),
    fun j => ⟨(core_arithmetic_exists_lem_1208 j).2 ▸ (core_arithmetic_exists_lem_1208 j).1, polynomial_rings_eq_lem_2634 j⟩, ?_⟩
  simp only [core_arithmetic_exists_lem_160, z, o, fun j => (h_le_hyp_9824 j).1, fun j => (h_le_hyp_9824 j).2, fun j => (core_arithmetic_exists_lem_1208 j).2] at core_arithmetic_eq_lem_8902
  exact core_arithmetic_eq_lem_8902

end UniformPoints2.MatrixLinearNs976
