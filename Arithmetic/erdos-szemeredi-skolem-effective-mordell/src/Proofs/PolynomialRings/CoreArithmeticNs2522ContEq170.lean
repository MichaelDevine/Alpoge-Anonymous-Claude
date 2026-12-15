import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticUnitPart25

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

open MeasureTheory

theorem cont_eq_lem_170 : IsMvpolyPolyWeightedHomogExistsPred28 := by
  refine fun g M => (matrix_linear_eq_lem_11532 g M).imp fun K h j l _ s hs hi => h j l s hs ?_
  rw [Fintype.linearIndependent_iff] at hi ⊢
  refine fun c hc => hi c (funext fun τ => funext fun a => ?_)
  have cont (G) : Continuous (mvpolyPolyDef_564 M τ.1 G) := (continuous_eval G).comp (continuous_pi (by
    rintro (b | b)
    exacts [continuous_const, (diff_eq_lem_16 τ.2 b).continuous]))
  have zero (z) : ∑ G : s, c G * mvpolyPolyDef_564 M τ.1 G z = 0 := by simpa [mvpolyPolyDef_564] using congrFun hc (τ, z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mvpolyPolyDef_1276, mvpolyPolyMatrixDef_24, ← integral_const_mul,
    ← mul_assoc]
  rw [← integral_finsetSum _ fun G _ => Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)]
  simp only [← Finset.sum_mul, zero, zero_mul, integral_zero, Pi.zero_apply]

end CoreArithmeticNs2522
