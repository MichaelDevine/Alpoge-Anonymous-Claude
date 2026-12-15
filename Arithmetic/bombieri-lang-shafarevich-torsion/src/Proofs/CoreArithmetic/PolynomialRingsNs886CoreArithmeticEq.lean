import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.PolynomialRingsNs886LogCardSum

set_option autoImplicit false
namespace UniformPoints2.PolynomialRingsNs886
theorem core_arithmetic_eq_lem_9086 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.IsMvpolyPolyDerivEqZeroPred4 := by
  intro k _ _ _ N σ δ F h3 hσ l h s
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h3
  obtain ⟨L, _, _, ξ, e, g, ind⟩ := gen (by omega) h s
  obtain ⟨a, a1, a2, a3⟩ := matrix_linear_eq_zero_lem_982 (k := k) hσ ξ
  obtain ⟨q, u, D, f, polynomial_rings_iff_lem_218, linear_recurrence_eq_lem_96, r⟩ := matrix_linear_prop_of_mvpoly_poly_lem_2 h s matrixLinearDef_1116 l ((e F).2 fun _ x => x) g ind _ rfl
  exact ⟨L, inferInstance, inferInstance, ξ, a, _, _, e, a1, a2, congrArg _ a3.symm, q, _, u, D, 1, f, polynomial_rings_iff_lem_218.tb,
    Matrix.ext fun i j => (polynomial_rings_iff_lem_218.dual i j).trans Matrix.one_apply.symm, Nat.one_pos, by omega, linear_recurrence_eq_lem_96, r⟩
end UniformPoints2.PolynomialRingsNs886
