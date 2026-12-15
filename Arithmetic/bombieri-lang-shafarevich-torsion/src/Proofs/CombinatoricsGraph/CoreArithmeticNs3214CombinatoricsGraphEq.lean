import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff

open Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces.CoreArithmeticNs3214

theorem combinatorics_graph_eq_lem_3000 : IsMatrixBijNormLePred → LinIndepSubmoduleMatrixStruct2 → IsMatrixNormLePred → ConvexMeasureNs1350 := by
  intro polynomial_rings_eq_lem_1228 gp matrix_linear_eq_lem_2250 r p T U V N x ε du hN e0 e1 t1
  obtain ⟨-, matrixLinearDef_936, -, -, g1, -⟩ := gp _ p fun b => suppCoeffDef (x b)
  have a := g1 fun a => suppCoeffDef (V * N a * Uᴴ)
  have e : (of fun a b => ⟪suppCoeffDef (V * N a * Uᴴ), suppCoeffDef (x b)⟫_ℂ) = of fun a b => ⟪suppCoeffDef (N a), suppCoeffDef (Vᴴ * x b * U)⟫_ℂ := by
    ext a b
    rw [of_apply, of_apply, ((polynomial_rings_eq_lem_1228 r).2 _ _).1, ((polynomial_rings_eq_lem_1228 r).2 _ _).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have b : ∏ a, ‖suppCoeffDef (V * N a * Uᴴ)‖ ^ 2 ≤ Real.exp (∑ a, (6 * ε + 2 * ‖suppCoeffDef T‖ ^ 4 - ‖suppCoeffDef (Tᴴ * N a - N a * Tᴴ)‖ ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => le_trans ?_ (Real.add_one_le_exp _)
    have := matrix_linear_eq_lem_2250 r T (N a) U V ε du (hN a).1 e0 e1 t1
    rw [(hN a).2] at this
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← neg_sub, Real.exp_neg] at b
  rw [← e, ← le_mul_inv_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left b matrixLinearDef_936)

end SmoothHypersurfaces.CoreArithmeticNs3214
