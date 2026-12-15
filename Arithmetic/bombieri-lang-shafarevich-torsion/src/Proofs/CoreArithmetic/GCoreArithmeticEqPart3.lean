import Proofs.PolynomialRings.GCoreArithmeticNs2390
import Proofs.PolynomialRings.PolynomialRingsNs936PolynomialRingsDvd
set_option autoImplicit false

namespace ProjectiveVarieties.G
open PolynomialRingsNs936
theorem core_arithmetic_eq_lem_7174 : PolynomialRingsStruct178 → CoreArithmeticNs2030 → IsMvpolyPolyPropPred138 → IsValLePred4 → PolyValStruct → IsPolyValExistsPred → IsPolynomialRingsEqPred1490 := by
  intro o matrix_linear_eq_lem_6526 matrix_deriv_coeff_eq_lem cr matrix_linear_le_lem_368 polynomial_rings_eq_lem_4466 N r K R _ _ _ _ x x' ψ v v' G O matrix_linear_eventually_lem_124
  obtain ⟨-, -, -, -, -, g⟩ := id v
  obtain ⟨-, -, -, -, -, g'⟩ := id v'
  obtain ⟨z, D, -, tb, du, -⟩ := id G
  have polynomial_rings_iff_lem_218 : UniformBounds.ArtinGaloisNs1316 z D := ⟨artin_galois_prop_of_abs_lem g, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have x0 := matrix_linear_ne_zero_of_matrix_lem_2 g (tb.1.transcendental 0)
  have h_eq_hyp_3304 := matrix_linear_ne_zero_of_matrix_lem_2 g' (tb.1.transcendental 0)
  obtain ⟨B, e, d, ⟨i, i0, polynomial_rings_eq_lem⟩, h⟩ := matrix_linear_eq_lem_6526 N K R x O x0 matrix_linear_eventually_lem_124
  obtain ⟨B', e', -, ⟨l, convexMeasureDef_642, artin_galois_le_lem_818⟩, h'⟩ := matrix_linear_eq_lem_6526 N K R x' O h_eq_hyp_3304 matrix_linear_eventually_lem_124
  have f := matrix_linear_exists_lem g i0 ((h i i0).1 polynomial_rings_eq_lem)
  have := mvpoly_poly_exists_lem_126 f
  have nm := (matrix_deriv_coeff_eq_lem N 2 K R x z D O v polynomial_rings_iff_lem_218 matrix_linear_eventually_lem_124).2
  rw [← e] at nm
  have key : ∀ j, x' j / x' l ∈ B := polynomial_rings_eq_lem_4466 N K R B O (fun j => x' j / x' l) d nm artin_galois_le_lem_818 fun U matrix_linear_eq_lem_1834 m j => by_contra fun n => by
    have coreArithmeticDef_426 (c : K) : algebraMap K R c ∈ U := (matrix_linear_eq_lem_1834 _ (B.algebraMap_mem c)).1
    obtain ⟨A, a, -, -, k⟩ := matrix_linear_eq_lem_6526 N K R x U x0 coreArithmeticDef_426
    obtain ⟨A', a', dA, -, k'⟩ := matrix_linear_eq_lem_6526 N K R x' U h_eq_hyp_3304 coreArithmeticDef_426
    have my := (k' l convexMeasureDef_642).1 m
    have nm' := (matrix_deriv_coeff_eq_lem N 2 K R x' z D U v' polynomial_rings_iff_lem_218 coreArithmeticDef_426).2
    rw [← a'] at nm'
    obtain ⟨⟨w, p, q, s⟩, t⟩ := matrix_linear_prop_of_matrix_lem o.val_abs_ne_zero_lem_4 polynomial_rings_iff_lem_218.fg tb matrix_linear_eq_lem_1834 dA f (matrix_linear_exists_lem g' convexMeasureDef_642 my) nm' (my j) n
    obtain ⟨⟨u, c, -⟩, -⟩ := matrix_deriv_coeff_eq_lem N 2 K R x z D U v polynomial_rings_iff_lem_218 coreArithmeticDef_426
    have le : A ≤ B := (k i i0).2 B matrix_linear_eq_lem_1834 ((h i i0).1 polynomial_rings_eq_lem)
    have mu (j) : u j ∈ A := by
      have := c.1 j
      rwa [← a] at this
    have submodule_eq_lem_196 (j) : w j ∈ GeneralTypeCase.Local2 K x' U := by
      rw [← a']
      exact s j
    exact (matrix_linear_le_lem_368 K R U z w u D polynomial_rings_iff_lem_218 p q fun j => t _ (le (mu j))).not_ge (cr N 2 K R x z D U v polynomial_rings_iff_lem_218 coreArithmeticDef_426 N r x' ψ u w G c submodule_eq_lem_196)
  rw [← e, ← e']
  exact SetLike.coe_subset_coe.2 ((h' l convexMeasureDef_642).2 B d key)
end ProjectiveVarieties.G
