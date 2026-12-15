import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5
import Proofs.MatrixLinear.MatrixLinearNs2608Fin

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem tensor_liouville_eq_lem_210 : IsMatrixLinearEqPred1590 := by
  intro PolynomialRingsNs712 K matrix_linear_exists_lem_470 cn matrix_linear_le_lem_2338 rr
  have cl := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem
  have polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4 := by
    intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM
    have g := K.complex_analytic_eq_lem_98 L Ω F t ht X b S M hM.pre
    refine ⟨K.val_fld_5176 L Ω F t ht X b S M hM.pre, fun β => (g β).1, fun β => (g β).2,
      fun n hn q hq => (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2,
      fun n E hE => ⟨matrix_linear_le_lem_2338 L Ω F t ht X b S M hM.pre n E hE, fun h y hy => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := (matrix_linear_exists_lem_470 L Ω F t ht X b S M hM.pre (fun i => (X.D (M.z i) ^ n)⁻¹) (X.R n E) _
      (fun h => inv_ne_zero (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre S.pos.some).2.2) (congrFun h _))
      (cl.val_fld_3990 _ _ _) (MatrixLinearNs1714.fin cl S n _) fun q hq core_arithmetic_eq_lem_15176 => by
        simp only [← div_eq_mul_inv] at core_arithmetic_eq_lem_15176 ⊢
        exact matrix_linear_le_lem_2338 L Ω F t ht X b S M hM.pre n E hE q hq core_arithmetic_eq_lem_15176).2 h y hy
    simp only [← div_eq_mul_inv] at h
    exact ⟨q, hq, fun i => (h i).1, funext fun i => (h i).2⟩
  refine ⟨polynomial_rings_eq_lem_4466, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn y hy
  have p0 : M.push 0 = 0 := funext M.core_arithmetic_eq_zero_lem_270
  have d0 : ∀ i, ((0 : ∀ i, SchemesCurvesNs8 L (S.K i)) i).deg_ne_lem = 0 := fun i => by simp [SchemesCurvesNs8.deg_ne_lem]
  have e1 := (rr L S n 0 {i | S.d i = 0} (by simp) (fun i hi => ⟨hi, (hB.1 i).2 hi, (d0 i).ge⟩)
    (fun β hβ h => ((hB.2 β hβ).1 h).ne') fun i hi => by
      rw [d0, add_zero]
      exact mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)).2
  simp only [d0, mul_zero, add_zero, ← Finset.mul_sum, K.degree L Ω F t ht X b S M hM.pre] at e1
  have g2 : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
  have e2 : (n • X.K + 0).deg_ne_lem = n * (2 * genus Ω F - 2) := by rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, cl.val_fld_2456]
  have matrix_linear_eq_lem_9940 := cl.val_fld_3828 Ω F (n • X.K + 0) (by nlinarith)
  obtain ⟨q, hq, h1, h2⟩ := ((polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).2 (by
    rw [p0, Frame.R]
    zify
    linarith) y (p0 ▸ hy)
  exact ⟨q, hq, (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg (by omega) hq 1).2 h1, h2⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
