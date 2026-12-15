import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CoreArithmetic.CoreArithmeticNs2006MatrixSumMem
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.PolynomialRingsNs654
open PureShimura K MatrixLinearNs1216.PolynomialRingsNs1260
theorem sumDef_10 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (co : IsDiffAbsExistsPred F) (sz : IsAbsNeZeroPred26 F) : complexAnalyticDef_122 (IsCombinatoricsGraphLePred60 F) := fun D R b s l => by
  obtain ⟨c, -⟩ := ComplexAnalyticNs36.at co g s 0 1
  obtain ⟨z, -⟩ := ComplexAnalyticNs36.at sz g s 0 1
  obtain ⟨_, _, p, -⟩ := (cn D).2.2.2.2
  have s1 := core_arithmetic_le_lem_846 g s 1
  replace l := (artin_galois_le_lem_1066 g R (i := 1) (j := 9) (k := 2)).trans (artin_galois_le_lem_1132 g l)
  generalize F^[1] R = r at c z s1 l
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 s1.1) D.n 0 := ⟨s1.2.1.1⟩
  have k := CoreArithmeticNs2006.sum_eq_lem_1274 (f := fun (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (q : Fin D.n × Fin D.n) => γ.1.1 q.1 q.2) fun γ δ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  have n : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, 0 ≤ ∏ q : Fin D.n × Fin D.n, ((1 + |(γ.1.1 q.1 q.2 : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  refine ⟨2 * Fintype.card (Fin D.n × Fin D.n), (absDef (coreArithmeticDef_2880 s1.1) _ 9).trans l, _, (summable_of_sum_le n k).mul_left
    ((1 + r * (1 + r) : ℝ) ^ (2 * Fintype.card (Fin D.n × Fin D.n))), ?_, fun y m γ => ?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le n k) (by positivity)).trans (by exact_mod_cast (absDef (coreArithmeticDef_2880 s1.1)
      ((1 + r * (1 + r)) ^ (2 * Fintype.card (Fin D.n × Fin D.n)) * 4 ^ Fintype.card (Fin D.n × Fin D.n)) 9).trans l)
  obtain ⟨p0, p1, -⟩ := p _ (polynomial_rings_mem_lem_578 γ m)
  rw [← mul_assoc, ← mul_pow]
  refine CoreArithmeticNs2006.card_abs_prod_le_lem_8 p0.le fun q => ?_
  have a : |(γ.1.1 q.1 q.2 : ℝ)| ≤ r * ((1 + ‖arithmeticAction γ.1 y‖) * (1 + ‖y‖)) := (z y m).2.2 _ (complex_analytic_eq_lem_976 γ.2).1 q.1 q.2
  nlinarith [mul_le_mul_of_nonneg_right a p0.le, norm_nonneg y, mul_le_mul_of_nonneg_left (add_le_add p1 (c _ (polynomial_rings_mem_lem_578 γ m)).1)
    (by positivity : 0 ≤ r * (1 + ‖y‖))]
end PureShimuraBounds.PolynomialRingsNs736.PolynomialRingsNs654
