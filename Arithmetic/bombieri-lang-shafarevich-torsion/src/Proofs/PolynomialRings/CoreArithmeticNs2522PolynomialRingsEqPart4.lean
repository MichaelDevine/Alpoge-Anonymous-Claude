import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1608
import Proofs.MatrixLinear.CoreArithmeticNs2522ExpNormLe
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs2230

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.CoreArithmeticNs3868 MvPolynomial

private theorem polynomial_rings_eq_of_matrix_lem_82 {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) :
    matrixMatrixDef_128 N Ω (convex_measure_exists_lem_240 Ω a) = ex (-(artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) • fun b => coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem N Ω a b := by
  funext b
  have e := congrFun (matrix_linear_eq_lem_2634 (P := (Ω, convex_measure_exists_lem_240 Ω a)) h b) (.inl (.inl true))
  simp only [derivAbsDef_20, derivAbsDef_14, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixDef_430,
    matrixAbsDef_4, one_mul] at e
  rw [matrixMatrixDef_128, e, Pi.smul_apply, smul_eq_mul, witt_subspace_ne_zero_lem_248 h, sum_eq_lem_754 h.1, ← mul_assoc, mul_mul_mul_comm,
    ← matrix_linear_eq_lem_4958, neg_add_cancel, matrix_linear_ne_zero_lem_322, one_mul]

theorem polynomial_rings_eq_lem_5346 : IsMvpolyPolyMatrixEqZeroPred6 coreArithmeticDef_644 := by
  intro g N k hN h₂ hk
  refine ⟨Nat.mul_pos hN hk, fun τ G h hG hz z => ?_⟩
  have even := even_iff_two_dvd.2 h₂
  obtain ⟨P, hP⟩ := MatrixLinearNs1282.polynomial_rings_prop_lem_1754 h
  obtain ⟨a, rfl⟩ := P.surjective z
  have link (a) : eval (matrixMatrixDef_128 N τ (convex_measure_exists_lem_240 τ a)) G = 0 ↔
      eval (fun b => coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem N τ a b) G = 0 := by
    rw [polynomial_rings_eq_of_matrix_lem_82 h, mvpoly_poly_eq_lem_864 hG, mul_eq_zero_iff_left (pow_ne_zero _ (matrix_linear_ne_zero_lem_362 _))]
  rw [hP, link]
  by_contra ne
  obtain ⟨l, hl⟩ := (AbelianHeightsNs520.eval (x := fun a b => coreArithmeticDef_2526 b * core_arithmetic_nonempty_lem N τ a b) (w := 1)
    (fun b => (AbelianHeightsNs520.const _).mul (witt_subspace_eq_lem_2652 h even b)) hG).polynomial_rings_exists_of_mvpoly_poly_lem_20 h even (Nat.mul_pos hN hk).ne'
    dvd_rfl (Function.ne_iff.2 ⟨a, ne⟩)
  refine hl ((link _).1 ?_)
  rw [core_arithmetic_eq_lem_118, matrix_linear_eq_lem_5394, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hz l.1 l.2

end CoreArithmeticNs2522
