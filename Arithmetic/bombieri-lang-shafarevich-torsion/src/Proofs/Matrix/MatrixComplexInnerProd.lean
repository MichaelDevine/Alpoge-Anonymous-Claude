import Proofs.MvPolynomial.MvpolyMatrixDet55

open Matrix
open scoped InnerProductSpace

namespace aux_sym_4033.aux_sym_8701

theorem aux_lem_16331 : matrixTraceComplexDef → matrixDetSubmoduleDef_5 → matrixComplexNormDef → AuxNs4266 := by
  intro aux_sym_2124 gp aux_sym_1945 r p T U V N x ε du hN e0 e1 t1
  obtain ⟨-, aux_sym_6713, -, -, g1, -⟩ := gp _ p fun b => aux_sym_317 (x b)
  have a := g1 fun a => aux_sym_317 (V * N a * Uᴴ)
  have e : (of fun a b => ⟪aux_sym_317 (V * N a * Uᴴ), aux_sym_317 (x b)⟫_ℂ) = of fun a b => ⟪aux_sym_317 (N a), aux_sym_317 (Vᴴ * x b * U)⟫_ℂ := by
    ext a b
    rw [of_apply, of_apply, ((aux_sym_2124 r).2 _ _).1, ((aux_sym_2124 r).2 _ _).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have b : ∏ a, ‖aux_sym_317 (V * N a * Uᴴ)‖ ^ 2 ≤ Real.exp (∑ a, (6 * ε + 2 * ‖aux_sym_317 T‖ ^ 4 - ‖aux_sym_317 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => le_trans ?_ (Real.add_one_le_exp _)
    have := aux_sym_1945 r T (N a) U V ε du (hN a).1 e0 e1 t1
    rw [(hN a).2] at this
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← neg_sub, Real.exp_neg] at b
  rw [← e, ← le_mul_inv_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left b aux_sym_6713)

end aux_sym_4033.aux_sym_8701
