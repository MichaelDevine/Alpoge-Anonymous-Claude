import Proofs.ComplexAnalytic.MatrixLinearNs1428MvpolyPolyStruct162
import Proofs.PolynomialRings.MatrixLinearNs1842MvpolyPolyExp
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)

theorem polynomial_rings_eq_lem_846 (mon : OptimalSubvarieties.MatrixLinearNs1428.IsMvpolyPolyExistsPred42) : IsMvpolyPolyExpExistsPred := by
  intro g r d e _ _ h S Γ C hc cn hm hP hC
  have key := mon g r d e h S Γ ⟨hc, cn, hP, hm, fun β hβ => ?_⟩
  · obtain ⟨𝔩, 𝔫, H⟩ := key
    exact ⟨𝔩, fun p hp q hq => ((H.matrix_linear_prop_lem_2132 _ ⟨q, hq, rfl⟩).2.1 ⟨p, hp, rfl⟩).2, H.span⟩
  obtain ⟨C', hC'⟩ := hβ.core_arithmetic_prop_of_prime_lem_8
  refine ⟨|C| * (1 + |C'|), fun u hu i j => ?_⟩
  have hy : 0 < u.im := hu
  have a0 := abs_nonneg C'
  have a1 : C' * Real.exp (C' * u.im) ≤ Real.exp ((1 + |C'|) * (1 + u.im)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show |C'| + |C'| * u.im ≤ _ by nlinarith))
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [le_abs_self C', Real.add_one_le_exp |C'|])
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le)) (Real.exp_pos _).le (Real.exp_pos _).le
  have a2 : 0 < ‖eval (β u).1 h‖ := norm_pos_iff.2 (hc.mem _ (hβ.mem u hu)).1
  refine (hC _ (hβ.mem u hu) _ (by nlinarith) ((hC' u hu).1.trans a1) ?_ i j).trans ?_
  · rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ a2 ((hC' u hu).2.trans a1)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

end OptimalSubvarieties.MatrixLinearNs1842
