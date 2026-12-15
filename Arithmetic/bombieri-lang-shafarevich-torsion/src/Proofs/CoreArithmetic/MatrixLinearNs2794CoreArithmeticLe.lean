import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.MatrixLinear.MatrixLinearNs2794MatrixLinearNs1262
set_option autoImplicit false

namespace MatrixLinearNs2554.MatrixLinearNs2794
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
open PolynomialRingsNs1172
theorem core_arithmetic_le_lem_5112 (g : ℕ) : IsMvpolyPolyCardExistsPred10 g ≤ T 20 g :=
  have a : ∀ {j}, Le j (T 0 g) g := Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  tensorLiouvilleDef_134 9 0 (Le.mul (Le.mul Le.abelian_heights_le_lem_14 (Le.mul (Le.mul a a) (Le.add a Le.abelian_heights_le_lem_14))) (Le.add (Le.pow (Le.add a Le.abelian_heights_le_lem_14) a) Le.abelian_heights_le_lem_14))
theorem mvpoly_poly_ne_zero_lem_320 : IsWittSubspaceMemPred12 := fun _ _ _ _ _ _ _ _ _ _ g _ _ f s a m ⟨_, p0, p1, p2⟩ => by
  obtain ⟨Q, q0, -, -, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := lead p0 p1 p2
  obtain ⟨q, r1, r2, matrix_linear_le_lem_238⟩ := matrix_linear_prop_of_matrix_lem f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 s (Polynomial.leadingCoeff_ne_zero.2 q0) (matrix_linear_ne_zero_lem_334.trans (Nat.le_mul_self g))
  obtain ⟨p, t1, t2⟩ := matrix_linear_le_lem_238 a m (mul_comm a _ ▸ (core_arithmetic_exists_lem_1208.up (Nat.le_mul_self g)).tac_step_4)
  exact ⟨p, q, t1.trans (core_arithmetic_le_lem_5112 g), r1.trans (core_arithmetic_le_lem_5112 g), r2, t2⟩
theorem matrixDef_8 : LinIndepAbsStruct := fun _ _ _ _ _ _ _ _ _ _ cr _ _ g l _ _ f f' u => by
  obtain ⟨Δ, d0, d1, d2⟩ := den ((Fintype.card_fin l).ge.trans (Nat.le_of_add_left_le f'.2.1)) f'.2.2
  obtain ⟨q, r1, r2, matrix_linear_le_lem_238⟩ := matrix_linear_prop_of_matrix_lem f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 u d0 d1
  exact ⟨q, core_arithmetic_le_lem_1264 (r1.trans (core_arithmetic_le_lem_5112 g)), r2, fun γ m e e0 h => (matrix_linear_le_lem_238 γ m (matrix_linear_prop_of_mvpoly_poly_lem_446 f.1 cr.dual ((map_ne_zero_iff _ f.1).2 d0) (MatrixLinearNs2282.matrix_linear_eq_of_mvpoly_poly_lem_274 d1) d2 e0 h)).imp
    fun _ p => ⟨core_arithmetic_le_lem_1264 (p.1.trans (core_arithmetic_le_lem_5112 g)), p.2⟩⟩
end MatrixLinearNs2554.MatrixLinearNs2794
