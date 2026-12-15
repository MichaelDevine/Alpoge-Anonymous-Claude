import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.MatrixLinear.MatrixLinearNs1938MatrixLinearNe

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem polynomial_rings_eq_lem_1646 : PolynomialRingsNs32 → IsConvexMeasureEqPred50 := by
  intro C n Z₀ B _ _ _ O Z Φ μ 𝓢 m t
  obtain ⟨a1, -, -, -, polynomial_rings_le_lem_1056, -⟩ := C.D1 n Z₀
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := C.D1 n (Z t)
  refine ⟨fun z => polynomial_rings_le_lem_1056 _ fun x hx => ?_, fun v z => ?_, fun a v w z => ?_⟩
  · obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := polynomial_rings_exists_lem_690 (c t) _ (mvpoly_poly_eq_lem_1986 _ (L.artin_galois_prop_lem_1672 t)).1 (mvpoly_poly_eq_lem_1986 _ ((Z t).artin_galois_prop_lem_1672 z)).1 (Φ t x) ⟨(MatrixLinearNs1938.convexMeasureDef_606 L t h1 h2).1, (MatrixLinearNs1938.core_arithmetic_mem_lem_2 _ _ _).1 hx⟩
    exact ⟨c₀, (a1 _ L.val_fld_474).1, h1, MatrixLinearNs1938.abelian_heights_lt_lem_46 L t h1 h2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    exact ⟨c t, MatrixLinearNs1938.matrix_linear_eq_lem_78 L t h1 h2 v⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    have p := (c t).map_source (MatrixLinearNs1938.convexMeasureDef_606 L t h1 h2).1
    exact MatrixLinearNs1938.matrix_linear_prop_of_mvpoly_poly_lem_16 L t h1 h2 ((mvpoly_poly_eq_lem_1986 _ (L.artin_galois_prop_lem_1672 t)).2 _ p).1 (polynomial_rings_eq_lem_3516 _ (mvpoly_poly_eq_lem_1986 _ (L.artin_galois_prop_lem_1672 t)).1 _ p).1 a v w

end ProjectiveVarieties.CoreArithmeticNs3214
