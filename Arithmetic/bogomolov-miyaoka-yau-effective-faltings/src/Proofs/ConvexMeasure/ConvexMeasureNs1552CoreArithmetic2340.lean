import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1552
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : MatrixLinearNs626 X n} {J : X → ℂ}

theorem core_arithmetic_prop_lem_2340 (sh : IsMvpolyPolyDerivNeZeroPred) (matrix_eq_lem_2602 : ConvexMeasureNs414) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : U.IsCoeffEqZeroPred6 V J) :
    ∃ N : ℕ → Set X, (∀ k, IsOpen (N k)) ∧ V.Ω ⊆ ⋃ k, N k ∧ ∀ k, ∃ O σ, U.IsDiffOnDiffMemPred O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N k ∩ U.Ω ⊆ σ '' O := by
  have hs := convex_measure_subset_lem_22 h
  have key : ∀ x ∈ V.Ω, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ O σ, U.IsDiffOnDiffMemPred O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N ∩ U.Ω ⊆ σ '' O := by
    intro x hx
    obtain ⟨O', τ, -, -, hτ⟩ := convex_measure_eq_lem_2014 sh h.1 x hx
    have hV := convex_measure_mem_lem_224 sh hU h hx
    have hA : {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝[U.Ω] x := by
      refine inter_mem hV ?_
      rw [nhdsWithin_restrict'' _ hV, inter_eq_right.2 hs]
      exact hτ
    obtain ⟨r, hr, σ, hσ, e⟩ := convex_measure_exists_lem_188 sh hU (hs hx)
    have hm : σ ⁻¹' {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝 (U.p x) := by
      rw [← mem_map, convex_measure_eq_lem_6402 sh hU hσ (mem_ball_self hr), e]
      exact hA
    obtain ⟨O, hO, hOo, h_eq_hyp_5250⟩ := _root_.mem_nhds_iff.1 (inter_mem hm (ball_mem_nhds _ hr))
    have h_mem_hyp_918 := polynomial_rings_prop_lem_960 hσ hOo fun ξ hξ => (hO hξ).2
    have core_arithmetic_eq_of_has_deriv_lem : σ '' O ∈ 𝓝[U.Ω] x := by
      rw [← e, ← convex_measure_eq_lem_6402 sh hU h_mem_hyp_918 h_eq_hyp_5250]
      exact image_mem_map (hOo.mem_nhds h_eq_hyp_5250)
    obtain ⟨N, hN, h_step_hyp_16150, hsub⟩ := mem_nhdsWithin.1 core_arithmetic_eq_of_has_deriv_lem
    refine ⟨N, hN, h_step_hyp_16150, O, σ, h_mem_hyp_918, fun ξ hξ => (hO hξ).1.1, fun ξ hξ ζ hζ hp => ?_, hsub⟩
    have : σ ξ = σ ζ := by rw [← (hO hξ).1.2, ← (hO hζ).1.2]; exact congrArg τ hp
    rw [← (h_mem_hyp_918.2.2 ξ hξ).2, ← (h_mem_hyp_918.2.2 ζ hζ).2, this]
  choose N hN h_step_hyp_16150 hO using key
  have := (matrix_eq_lem_2602 n X V h.1).1.2.1
  obtain ⟨s, mvpoly_poly_supp_mem_lem_114, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : V.Ω => Subtype.val ⁻¹' N x x.2)
    fun x => ((hN x x.2).preimage continuous_subtype_val).mem_nhds (h_step_hyp_16150 x x.2)
  have hmem : ∀ x : V.Ω, ∃ y ∈ s, x.1 ∈ N y y.2 := fun x => by simpa using hcov.ge (mem_univ x)
  obtain ⟨x₀, hx₀⟩ := h.2.1
  obtain ⟨c, hc⟩ := mvpoly_poly_supp_mem_lem_114.exists_eq_range ((hmem ⟨x₀, hx₀⟩).imp fun y hy => hy.1)
  refine ⟨fun k => N (c k) (c k).2, fun k => hN _ _, fun x hx => ?_, fun k => hO _ _⟩
  obtain ⟨y, hy, hxy⟩ := hmem ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := hc.subset hy
  exact mem_iUnion.2 ⟨k, hxy⟩

theorem sum_eq_of_measurable_lem (matrix_eq_lem_2602 : ConvexMeasureNs414) [MeasurableSpace X] [BorelSpace X] (hU : U.IsMvpolyPolyAbsNeZeroPred2) {g : ℕ → X → ℝ≥0∞}
    (hg : ∀ k, Measurable (U.Ω.domRestrict (g k))) : U.mass_2 (fun x => ∑' k, g k x) = ∑' k, U.mass_2 (g k) := by
  obtain ⟨μ, -, -, hμ⟩ := (matrix_eq_lem_2602 n X U hU).1.2.2.2
  rw [(hμ (fun x => ∑' k, g k x) (Measurable.tsum hg)).2]
  simp only [fun k => (hμ _ (hg k)).2]
  exact lintegral_tsum fun k => (hg k).aemeasurable

theorem measurable_prop_of_cont_lem_2 [MeasurableSpace X] [BorelSpace X] {A S : Set X} {F : X → ℝ≥0∞}
    (hS : MeasurableSet S) (hF : ContinuousOn F (S ∩ A)) : Measurable (A.domRestrict (S.indicator F)) := by
  classical
  have hc : ContinuousOn (fun x : A => F x) (Subtype.val ⁻¹' S) :=
    hF.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩
  have := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const (measurable_subtype_coe hS)
  convert this using 1
  ext x
  simp [indicator, piecewise]

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1552
