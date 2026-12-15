import Proofs.ComplexAnalytic.PolynomialRingsNs120ContInjCard
import Proofs.ComplexAnalytic.ComplexAnalyticNs128ComplexAnalyticEq
import Proofs.CombinatoricsGraph.ConvexMeasureNs2090ConvexMeasureExists

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128

theorem core_arithmetic_eq_lem_24680 (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32) : IsDetNeZeroPred := fun s ζ R a n q m f G G' T κ hR hm hN hA hM hS hκ hΓ => by
  have h := complex_analytic_eq_of_inj_lem_8 (a := a) id Function.injective_id
  have r : 16 ≤ R := le_trans (by norm_num) hR
  have ha := hM.dim.1
  have hB : 16 * R ≤ A 3 R := by
    have h1 := polynomial_rings_le_lem_1128 ((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.2.2 0 0 R 0).2.2 r)
    have h2 : A 1 R ≤ A 3 R := ack_mono_right 6 ((lt_ack_right 6 R).trans (lt_ack_right 6 _)).le
    refine le_trans ?_ (h1.trans h2)
    rw [pow_succ]
    exact Nat.mul_le_mul_right R (r.trans (Nat.le_self_pow (by norm_num) R))
  have cd : Fintype.card (Fin a ⊕ Fin a) = a + a := by simp
  obtain ⟨L, -, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338⟩ := matrix_linear_prop_of_matrix_lem CoreArithmeticNs1418.ConvexMeasureNs2090.combinatorics_graph_eq_lem_1192 CoreArithmeticNs1418.ConvexMeasureNs2090.combinatorics_graph_eq_lem_2238 CoreArithmeticNs1418.ConvexMeasureNs2090.matrix_linear_eq_lem_9220 core_arithmetic_lt_lem_330
    (h.up (fun _ => id) (by omega) (CoreArithmeticNs1418.CoreArithmeticNs484.core_arithmetic_eq_lem_2402 h.core_arithmetic_eq_lem_22208 (by omega)))
    (CoreArithmeticNs1418.ConvexMeasureNs2090.matrix_linear_eq_lem_244 _ _ (A 3 R) (by omega) (by rw [card_mem_lem_30, cd]; omega)
      (((MatrixLinearNs2726.A.matrix_linear_eq_lem_5176.1 _ _ _ 0).2.2.2.2.2.2.1 (complex_analytic_mem_lem_26 id).1).2.1 _ (by omega))) le_rfl hR hm hN hA hM hS hκ hΓ
  obtain ⟨K, hK⟩ := CoreArithmeticNs1418.ConvexMeasureNs2090.card_iff_lem_20 _ L 14 _ (by omega) (by norm_num) sqrtNormIntegralDef (complex_analytic_eq_lem_494 core_arithmetic_le_lem_1308 (by norm_num))
  exact ⟨_, inferInstance, inferInstance, L, K, matrixLinearDef_10 id, by omega, hK, h.matrix_linear_eq_lem_6810.continuous, exp_inj_abs_le_lem, h.polynomial_rings_eq_lem_3886,
    fun i => i.rec core_arithmetic_le_lem_2090 fun p => core_arithmetic_le_lem_6338 p.1 p.2⟩

end PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128
