import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually
import Proofs.PolynomialRings.MatrixLinearNs116SplittingPolynomialRingsSplitting
import Proofs.ConvexMeasure.MatrixLinearNs116CoreArithmeticEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs2030
open Hyperbolic (Space2 matrixNormSumDef)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ}

structure ConvexMeasureNs114 (Y Z : MatrixLinearNs626 X n) (J : X → ℂ) : Prop where
  left : Y.IsMvpolyPolyAbsNeZeroPred2
  right : Z.IsMvpolyPolyAbsNeZeroPred2
  abs_exists_fld : ∃ h, Y.ComplexAnalyticNs154 h ∧ Z.Ω = {x ∈ Y.Ω | h x ≠ 0}
  dense : Y.Ω ⊆ closure Z.Ω
  null : volume (Y.p '' (Y.Ω \ Z.Ω)) = 0
  polynomial_rings_iff_lem_422 : ∀ f, (core_arithmetic_prop_lem_2 Y Z).ComplexAnalyticNs154 f ↔ Z.ComplexAnalyticNs154 f
  val_fld_3654 : Z.ComplexAnalyticNs154 J
  matrix_det_ne_zero_of_mvpoly_poly_lem : ∀ x ∈ Z.Ω, J x ≠ 0
  sum_mem_lem_2074 : ∀ g : X → ℝ≥0∞, ContinuousOn g Z.Ω → Z.mass_2 g = Y.mass_2 fun x => ‖J x‖ₑ ^ 2 * g x

theorem cont_sum_eq_lem_6 {π : X' → X} {A : Set X} (hπ : IsCoveringMapOn π A)
    (hf : ∀ x ∈ A, (π ⁻¹' {x}).Finite) {g : X' → ℝ≥0∞} (hg : ContinuousOn g (π ⁻¹' A)) :
    ContinuousOn (fun x => ∑' z : π ⁻¹' {x}, g z) A := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, -⟩ := polynomial_rings_exists_lem_234 hπ hb
  have : Fintype (π ⁻¹' {b}) := (hf b hb).fintype
  have hc : ContinuousOn (fun y => ∑ i, g (σ i y)) (A ∩ O) := continuousOn_finsetSum _ fun i _ =>
    hg.comp ((hσ.continuousOn i).mono inter_subset_right) fun y hy => by
      rw [mem_preimage, hσ.polynomial_rings_eq_lem_16 i hy.2]
      exact hy.1
  rw [← continuousWithinAt_inter (hσ.isOpen.mem_nhds hbO)]
  exact hc.congr (fun y hy => mvpoly_poly_sum_eq_zero_lem (hσ.bijOn y hy.2) g) b ⟨hb, hbO⟩

theorem matrix_linear_prop_lem_2044 (sh : IsMvpolyPolyDerivNeZeroPred) (co : CoreArithmeticNs3562) (ch : IsPolynomialRingsIffPred4) (cm : IsContNormEqPred) {U V : MatrixLinearNs626 X n}
    {J : X → ℂ} {π : X' → X} (hU : U.IsMatrixLinearEqPred1430) (h : U.IsCoeffEqZeroPred6 V J) (hπ : U.AbelianHeightsNs8 π d) :
    ConvexMeasureNs114 (U.pull π) (V.pull π) (J ∘ π) := by
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  obtain ⟨hπ', hd, hh, -⟩ := hc X' π d hπ
  obtain ⟨hU₁, -, hU₃, -, -, -, -, h_step_hyp_1970, -⟩ := co n X X' U π d hU.1 hπ
  obtain ⟨hV₁, -, hV₃, -, -, -, -, h_step_hyp_6236, -⟩ := co n X X' V π d hV.1 hπ'
  refine ⟨hU₁, hV₁, ?_, hd, ?_, hh, hV₃ J h.2.2.2.2.1.1, fun z hz => h.2.2.2.2.2.1 _ hz, fun g hg => ?_⟩
  · obtain ⟨u, hu, h_step_hyp_61992, -⟩ := h.2.2.1
    exact ⟨u ∘ π, hU₃ u hu.1, congrArg (preimage π) h_step_hyp_61992⟩
  · refine measure_mono_null ?_ (convex_measure_eq_zero_lem_674 sh hU h)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z, hz, rfl⟩
  · rw [h_step_hyp_6236, h_step_hyp_1970, cm n X U V J hU h _
      (cont_sum_eq_lem_6 hπ'.1 (fun x hx => finite_of_encard_eq_coe (hπ'.2 x hx)) hg)]
    congr 1
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Function.comp_apply, show π z = x from z.2]

namespace ConvexMeasureNs114
variable {Y Z : MatrixLinearNs626 X n} {J f g : X → ℂ}

theorem matrix_linear_eq_lem_108 (h : ConvexMeasureNs114 Y Z J) : Z.Ω ⊆ Y.Ω := by
  obtain ⟨u, -, hu⟩ := h.abs_exists_fld
  exact hu ▸ sep_subset _ _

theorem artin_galois_prop_lem_1672 (h : ConvexMeasureNs114 Y Z J) (hf : Y.ComplexAnalyticNs154 f) : Z.ComplexAnalyticNs154 f := (h.polynomial_rings_iff_lem_422 f).1 (cont_eq_lem_334 h.matrix_linear_eq_lem_108 hf)

theorem polynomial_rings_eq_zero_lem_8 (sh : IsMvpolyPolyDerivNeZeroPred) (h : ConvexMeasureNs114 Y Z J) (hf : Y.ComplexAnalyticNs154 f) (h₀ : ∀ x ∉ Y.Ω, f x = 0)
    (hz : ∀ x ∈ Z.Ω, f x = 0) : f = 0 := by
  funext x
  by_cases hx : x ∈ Y.Ω
  · have hc : ContinuousWithinAt f Z.Ω x := ((sh n X Y h.left).2.2.2.2.2.1 f hf x hx).mono h.matrix_linear_eq_lem_108
    have hm := hc.mem_closure (h.dense hx) (t := {0}) hz
    simpa using hm
  · exact h₀ x hx

end ConvexMeasureNs114

theorem matrix_linear_eq_of_submodule_lem_60 {X : Type} {A B : Set (X → ℂ)} (u : X → ℂ) (hA : (Submodule.span ℂ A : Set (X → ℂ)) = A)
    (hB : (fun g => g * u) '' A = B) (hi : ∀ g ∈ A, g * u = 0 → g = 0) : dim B = dim A := by
  have hm : Submodule.span ℂ B = LinearMap.range ((LinearMap.mulRight ℂ u).domRestrict (Submodule.span ℂ A)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← hB]
    rfl
  rw [dim, hm]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun g hg => Subtype.ext (hi g.1 ?_ hg))
  exact hA.subset g.2

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs2030
