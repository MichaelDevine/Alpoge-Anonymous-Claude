import Proofs.PolynomialRings.CoreArithmeticNs234Gen
set_option autoImplicit false

namespace SmoothHypersurfaces.CoreArithmeticNs3214
open MvPolynomial
variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}
theorem PolynomialRingsNs1298.core_arithmetic_prop_lem_8 {e e' a a' : ι → Module.End ℂ S} (he : ∀ i, MatrixLinearNs42 (e i) (e' i)) (ha : ∀ i, MatrixLinearNs42 (a i) (a' i)) (c : ∀ i, Commute (e' i) (a' i)) :
    MatrixLinearNs42 (∑ i, e i * a i) (∑ i, e' i * a' i) := fun u v => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(c i).eq, Module.End.mul_apply, Module.End.mul_apply, he i, ha i]
theorem PolynomialRingsNs1298.add (h : MatrixLinearNs42 X X') (h' : MatrixLinearNs42 Y Y') : MatrixLinearNs42 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h u v, h' u v]
theorem PolynomialRingsNs1298.core_arithmetic_prop_lem_12 (h : MatrixLinearNs42 X X') (h' : MatrixLinearNs42 Y Y') : MatrixLinearNs42 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h u v, h' u v]

theorem polynomial_rings_eq_lem_852 : CoreArithmeticNs134 → IsDerivSumEqPred → IsConvexMeasureEqPred106 := by
  intro l _ n S _ _ M F
  have l := l n S M
  obtain ⟨⟨a1, a2⟩, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := CoreArithmeticNs234.all (CoreArithmeticNs234.matrix_linear_iff_lem_120 l F) (D := M.D F) (D' := M.D' F) (P := M.P F) (P' := M.P' F) rfl rfl rfl rfl rfl
  exact ⟨PolynomialRingsNs1298.core_arithmetic_prop_lem_12 (PolynomialRingsNs1298.core_arithmetic_prop_lem_8 (fun i => M.matrix_linear_le_lem_378.adj (.inl i)) (fun i => M.artin_galois_exists_lem_864 (pderiv i F)) fun i => (l.em _ _).2.2.2)
      (PolynomialRingsNs1298.core_arithmetic_prop_lem_8 (fun i => M.matrix_linear_le_lem_378.adj (.inr i)) (fun i => (l.prop_fld_1238 i).symm) fun i => (l.tensor_liouville_eq_lem _ _).2.2.1), mvpoly_poly_eq_lem_1986,
    PolynomialRingsNs1298.add (PolynomialRingsNs1298.core_arithmetic_prop_lem_8 (fun i => M.matrix_linear_le_lem_378.adj (.inl i)) l.prop_fld_1238 fun i => (l.tensor_liouville_eq_lem _ _).2.2.2)
      (PolynomialRingsNs1298.core_arithmetic_prop_lem_8 (fun i => M.matrix_linear_le_lem_378.adj (.inr i)) (fun i => (M.artin_galois_exists_lem_864 (pderiv i F)).symm) fun i => (l.em _ _).2.2.1), polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, c1, c2, (add_comm _ _).trans matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, a2.trans a1.symm⟩
end SmoothHypersurfaces.CoreArithmeticNs3214
