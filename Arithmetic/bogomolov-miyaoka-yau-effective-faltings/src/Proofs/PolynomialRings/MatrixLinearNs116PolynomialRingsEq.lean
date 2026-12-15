import Proofs.ConvexMeasure.PolynomialRingsNs1886ConvexMeasure1464
import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRingsMvpoly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs1886
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U V : MatrixLinearNs626 X n} {J : X → ℂ} {π : X' → X}

private theorem polynomial_rings_eq_lem_3608 (h : U.IsCoeffEqZeroPred6 V J) (hπ : U.AbelianHeightsNs8 π d) : V.AbelianHeightsNs8 π d :=
  ⟨hπ.1.mono (convex_measure_subset_lem_22 h), fun x hx => hπ.2 x (convex_measure_subset_lem_22 h hx)⟩

private theorem polynomial_rings_eq_lem_6220 (h : U.IsCoeffEqZeroPred6 V J) (j : Fin n) : V.MatrixLinearNs1264 fun x => U.p x j := by
  have := h.2.2.2.1 _ (mvpoly_poly_eq_lem_316 (U := U) (MvPolynomial.X j))
  simpa only [MvPolynomial.eval_X] using this

theorem polynomial_rings_iff_lem_422 (sh : IsMvpolyPolyDerivNeZeroPred) (co : CoreArithmeticNs3562) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : U.IsCoeffEqZeroPred6 V J) (hπ : U.AbelianHeightsNs8 π d)
    (f : X' → ℂ) : ((core_arithmetic_prop_lem_2 U V).pull π).ComplexAnalyticNs154 f ↔ (V.pull π).ComplexAnalyticNs154 f := by
  have hV := polynomial_rings_eq_lem_3608 h hπ
  have hc : ContinuousOn π (π ⁻¹' V.Ω) := hV.1.continuousOn
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (convex_measure_subset_lem_22 h)
  constructor
  · intro hf
    have hl : IsConvexMeasureEventuallyPred30 (core_arithmetic_prop_lem_2 (U.pull π) (V.pull π)) := by
      refine convex_measure_prop_lem_470 sh (co n X X' U π d hU hπ).1 hs fun z hz => ?_
      have hz' : ContinuousWithinAt π (π ⁻¹' U.Ω) z := hπ.1.continuousOn z (hs hz)
      exact hz'.tendsto_nhdsWithin (fun _ hy => hy) (convex_measure_mem_lem_224 sh hU h hz)
    exact convex_measure_prop_lem_1106 hl rfl (fun j => matrix_linear_eq_lem_9738 hc (polynomial_rings_eq_lem_6220 h j).1) hf
  · intro hf
    exact convex_measure_prop_lem_1106 (convex_measure_eq_lem_2014 sh (co n X X' V π d h.1 hV).1) rfl
      (fun j => matrix_linear_eq_lem_9738 (W := core_arithmetic_prop_lem_2 U V) hc (convex_measure_eq_lem_5380 h j)) hf

theorem matrix_linear_eq_lem_3528 (sh : IsMvpolyPolyDerivNeZeroPred) (co : CoreArithmeticNs3562) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : U.IsCoeffEqZeroPred6 V J) (hπ : U.AbelianHeightsNs8 π d)
    {f : X' → ℂ} (hf : (U.pull π).MatrixLinearNs1264 f) : (V.pull π).MatrixLinearNs1264 f := by
  have hV := polynomial_rings_eq_lem_3608 h hπ
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (convex_measure_subset_lem_22 h)
  have hm := (co n X X' V π d h.1 hV).2.2.2.1
  refine polynomial_rings_prop_of_mvpoly_poly_lem_406 hs (fun z hz => hU.2.1 _ (hs hz)) (fun j => hm _ (polynomial_rings_eq_lem_6220 h j))
    (hm _ (h.2.2.2.1 _ (mvpoly_poly_eq_lem_2312 hU.2.1))) hf ((polynomial_rings_iff_lem_422 sh co hU h hπ f).1 ?_)
  exact cont_eq_lem_334 hs hf.1

end PolynomialRingsNs1886

theorem polynomial_rings_eq_lem_6488 : IsPolynomialRingsEqPred538 := by
  intro _ IsSchemesCurvesNeZeroPred10 sh co _ n X _ U V J hU h
  have hd := convex_measure_subset_lem sh hU h
  refine ⟨⟨h.1, h.2.1, ?_⟩, hd, fun X' _ π d hπ => ⟨PolynomialRingsNs1886.polynomial_rings_eq_lem_3608 h hπ,
    PolynomialRingsNs1886.convex_measure_subset_lem_26 hπ.1 hd, PolynomialRingsNs1886.polynomial_rings_iff_lem_422 sh co hU.1 h hπ,
    fun _ hf => PolynomialRingsNs1886.matrix_linear_eq_lem_3528 sh co hU.1 h hπ hf⟩⟩
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, h_step_hyp_61992, -⟩ := h.2.2.1
  rw [h_step_hyp_61992] at hx ⊢
  exact PolynomialRingsNs1886.abs_ne_zero_lem_264 IsSchemesCurvesNeZeroPred10 sh hU hg.1 ⟨x, hx⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
