import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

theorem inj_zmod_eq_lem_16 : IsPrimeInjZmodLePred := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have h_exp_le_hyp_114 : MatrixLinearNs1134 (zmodZmodDef p j ∘ E) := hE.comp (inj_zmod_eq_lem_18 hj)
  have hi' : Indep (zmodZmodDef p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (zmodZmodDef p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := h_exp_le_hyp_114.core_arithmetic_ne_zero_lem_424 hi'
  have hG := L.good j
  have convex_measure_eq_lem_1910 : ConvexMeasureStruct116 (MatrixLinearNs1998 D η l j) := convex_measure_eq_lem_2480 fun _ => (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, on, -⟩ := val_mem_lem ⟨hG.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_exp_le_hyp_114, (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_exp_le_hyp_114).on hB.ge⟩
    ⟨convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_exp_le_hyp_114, (convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_exp_le_hyp_114).on hB.ge⟩ ((hG.convex_measure_eq_of_measurable_lem_2 h h_exp_le_hyp_114).1.trans hB.top.symm)
  have keep := convex_measure_eq_lem_6284 p hc' matrix_linear_eq_lem_3368 (fun v => (convex_measure_eq_zero_lem_976 matrix_linear_eq_lem_3368 ⟨hG.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ h_exp_le_hyp_114, (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_exp_le_hyp_114).on hB.ge⟩
    ⟨coreArithmeticDef_824, on⟩ ((hy v).IsTensorLiouvilleLtPred hZ')).1) α s
  simp only [ConvexMeasureNs1340.up, convex_measure_eq_lem_5090 (α • _), convex_measure_eq_lem_5090 (((k : ℝ≥0) * α) • _)]
  exact keep

end Arithmetic2.E.CoreArithmeticNs4020
