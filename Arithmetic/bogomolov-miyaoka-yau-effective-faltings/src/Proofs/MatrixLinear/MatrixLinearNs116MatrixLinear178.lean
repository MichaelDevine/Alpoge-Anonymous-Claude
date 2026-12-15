import Proofs.ConvexMeasure.ConvexMeasureNs1986SumNeZero

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1986

theorem matrix_linear_prop_lem_178 (mvpolyPolyDef_182 : IsMvpolyPolyProdExistsPred2) (en : ConvexMeasureStruct132) (el : DiffOnDiffContStruct) {X : Type} [TopologicalSpace X]
    {C : MatrixLinearNs626 X 1} (hC : C.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : C.ConvexMeasureAlgebraNs φ) : C.IsMvpolyPolyLogExistsPred16 φ (C.degree_2 φ) := by
  obtain ⟨k, β, e, σ, r, hE⟩ := en X C hC
  obtain ⟨-, -, -, horder, IsPolyCoeffNatDegLePred6, -⟩ := el X C k β e σ r hC hE
  choose a ha using fun i => horder φ i hφ
  have h := IsPolyCoeffNatDegLePred6 φ a ((mvpolyPolyDef_182 1 X C hC).2.2.2.2.2.2.2.2 φ hφ).1 ha
  rwa [artin_galois_eq_lem_4052 hC.1 h]

end ConvexMeasureNs1986

open ConvexMeasureNs1986 in
theorem matrix_linear_eq_lem_4688 : IsPolynomialRingsEqPred1618 := by
  intro sh _ mvpolyPolyDef_182 en el X _ C hC
  refine ⟨fun _ _ => artin_galois_eq_lem_4052 hC.1, artin_galois_eq_lem_4052 hC.1 (log_norm_sum_mem_lem sh hC), fun f hf h₀ => ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hC.1
    have h_step_hyp_30254 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := by
      rwa [show (fun _ : Fin 1 => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)]
    exact artin_galois_eq_lem_4052 hC.1 (log_norm_exists_of_mvpoly_poly_lem sh mvpolyPolyDef_182 hC hf h_step_hyp_30254 fun x hx => h₀ x hx.1).1
  · exact convex_measure_le_lem_3414 sh mvpolyPolyDef_182 hC hB (matrix_linear_prop_lem_178 mvpolyPolyDef_182 en el hC (Submodule.subset_span hB))
  · have h := matrix_linear_prop_lem_178 mvpolyPolyDef_182 en el hC hφ
    refine ⟨h, fun c => artin_galois_eq_lem_4052 hC.1 (convex_measure_eq_lem_4060 hC c h), fun ψ hψ => ?_, fun X' _ π d hπ =>
      artin_galois_eq_lem_4052 (C := C.pull π) hC.1 (convex_measure_prop_lem_254 hC h hπ)⟩
    have h' := matrix_linear_prop_lem_178 mvpolyPolyDef_182 en el hC hψ
    exact ⟨artin_galois_eq_lem_4052 hC.1 (convex_measure_prop_lem_1294 hC h h'), fun ⟨_, hc⟩ =>
      convex_measure_le_lem_3986 sh hC h h' finite_empty fun _ _ x hx => hc x hx.1⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
