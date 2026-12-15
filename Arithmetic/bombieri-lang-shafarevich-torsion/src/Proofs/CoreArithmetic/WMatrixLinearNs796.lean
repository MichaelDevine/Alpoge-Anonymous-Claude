import Proofs.PolynomialRings.WMatrixStruct62

set_option autoImplicit false
namespace PolynomialRingsNs2250.W
def MatrixLinearNs796 : MatrixLinearNs2814 := fun _ K => K = ⊥
def IsCoreArithmeticEqPred2644 : Prop := ∀ (A : PolynomialRingsNs2250.A.ArtinGaloisNs1916) (W : ArtinGaloisJoinNs) (O : W.V), ConvexMeasurePermNs (polynomialRingsDef_30 A) O → IsArtinGaloisLtPred (⊥ : W.F) ⊤ → IsArtinGaloisEqPred166 (⊥ : W.F) ⊤ → IsSaturated O ⊥ ⊤
theorem core_arithmetic_eq_lem_24546 (polynomial_rings_ne_zero_of_matrix_abs_lem : IsArtinGaloisExistsPred476) (mvpoly_poly_ideal_mem_lem_34 : ∀ A, IsMatrixLinearEqPred10 MatrixLinearNs796 (polynomialRingsDef_30 A)) (sum_exists_of_lin_indep_lem : WittSubspaceNs70) (e : IsConvexMeasureEqPred150) (convex_measure_eq_lem_4656 : IsMvpolyPolyMemPred14) (complex_analytic_ne_zero_lem_6 : IsMatrixLinearEqPred502) (artin_galois_eq_lem_1526 : IsMatrixLinearEqPred1306) : IsCoreArithmeticEqPred2644 := by
  intro A W O matrix_linear_le_lem_2338 m r
  by_contra n
  obtain ⟨j, q⟩ := ((polynomial_rings_ne_zero_of_matrix_abs_lem W ⊥ ⊥ m.1 m.1).2 O matrix_linear_le_lem_2338.1).1.exists
  refine matrix_linear_eq_lem_192 (mvpoly_poly_ideal_mem_lem_34 A) sum_exists_of_lin_indep_lem e convex_measure_eq_lem_4656 complex_analytic_ne_zero_lem_6 artin_galois_eq_lem_1526 W O ⊥ ⊥ ⊤ matrix_linear_le_lem_2338 m ⟨m.1, le_rfl, rfl, fun _ h _ => h⟩ ⟨j, j, q, q, rfl⟩ (fun K k l s => ?_) r
  rcases (bot_le : ⊥ ≤ K).eq_or_lt with rfl | lt
  · exact n s
  · exact m.2.2.2 K k lt l
end PolynomialRingsNs2250.W
