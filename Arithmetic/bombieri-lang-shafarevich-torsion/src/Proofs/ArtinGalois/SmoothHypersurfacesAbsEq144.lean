import Proofs.PolynomialRings.SmoothHypersurfacesConvexMeasureEq

open MvPolynomial Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace SmoothHypersurfaces

theorem abs_eq_lem_144 : WittSubspaceNs904.MvpolyPolyStruct278 → MatrixLinearNs2330 → MvpolyPolyValStruct → MvpolyPolyValStruct6 := by
  intro artin_galois_mem_lem_526 polynomial_rings_eq_lem_3886 IsNormAbsLtPred K ι _ _ _ s p m x ψ τ f mvpolyPolySuppDef_90 polynomial_rings_eq_lem_1186 ind linear_recurrence_eq_lem_96 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, h_eq_hyp_8246, hπ, polynomial_rings_lt_lem_158, alt, fin_place_ideal_val_le_lem, -⟩ := IsNormAbsLtPred K ι s x ψ mvpolyPolySuppDef_90 polynomial_rings_eq_lem_1186
  obtain ⟨e, q, c, c0, hq⟩ := PolynomialRingsNs1130.forms Y.x_zero Y.adjoin_x fun i => f * mvpoly_poly_eq_lem τ i
  obtain ⟨G, g, -, matrixLinearDef_936, h⟩ := artin_galois_mem_lem_526 ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (PolynomialRingsNs1130.convex_measure_eq_lem_120 polynomial_rings_eq_lem_3886 polynomial_rings_lt_lem_158 alt p0 ind linear_recurrence_eq_lem_96 fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := PolynomialRingsNs1130.pull h_eq_hyp_8246 hπ c0 linear_recurrence_eq_lem_96 (fun i => (hq i).2) matrixLinearDef_936
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, core_arithmetic_eq_lem_15176⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, matrix_linear_le_lem_2088, fin_place_ideal_val_le_lem F T y on good, fun i => by rw [core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_12402, div_mul_cancel₀ _ matrix_linear_lt_lem_352]⟩

end SmoothHypersurfaces
