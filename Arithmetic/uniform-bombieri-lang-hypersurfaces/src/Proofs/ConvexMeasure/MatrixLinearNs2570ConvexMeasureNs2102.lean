import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : MatrixLinearNs626 X n} {f : X → ℂ}

structure ConvexMeasureNs2102 (U V : MatrixLinearNs626 X n) : Prop where
  subset : V.Ω ⊆ U.Ω
  mem_nhdsWithin : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x
  prop_fld_700 : ∀ i, (core_arithmetic_prop_lem_2 U V).ComplexAnalyticNs154 fun x => V.p x i
  det_ne_zero : ∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det ≠ 0

theorem ConvexMeasureNs2102.convex_measure_exists_lem_112 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : ConvexMeasureNs2102 U V) {x : X} (hx : x ∈ V.Ω) :
    ∃ (O : Set (Space2 n)) (T : Space2 n → Space2 n), IsOpen O ∧ U.p x ∈ O ∧ DifferentiableOn ℂ T O ∧
      (fderiv ℂ T (U.p x)).det ≠ 0 ∧ ∀ᶠ y in 𝓝[V.Ω] x, T (U.p y) = V.p y := by
  obtain ⟨O, σ, hσ, hO, he⟩ := convex_measure_prop_lem_470 sh hU h.subset h.mem_nhdsWithin x hx
  have h_step_hyp_23708 : U.IsDiffOnDiffMemPred O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.subset (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩
  refine ⟨O, V.p ∘ σ, hσ.1, hO, differentiableOn_pi.2 fun i => h.prop_fld_700 i O σ hσ,
    h.det_ne_zero O σ h_step_hyp_23708 _ hO (hσ.2.2 _ hO).1, he.mono fun y hy => ?_⟩
  exact congrArg V.p hy

theorem ConvexMeasureNs2102.convex_measure_prop_lem_1064 (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : ConvexMeasureNs2102 U V) :
    IsLocalHomeomorph (V.Ω.domRestrict U.p) := by
  have hi : IsOpenEmbedding (inclusion h.subset) := .inclusion h.subset (isOpen_iff_mem_nhds.2 fun x hx =>
    preimage_coe_mem_nhds_subtype.2 (h.mem_nhdsWithin x hx))
  have hp : IsLocalHomeomorph (U.Ω.domRestrict U.p) := fun x => hU.2.2.1.isLocalHomeomorphOn x (hU.2.1 x x.2)
  exact hp.comp hi.isLocalHomeomorph

theorem ConvexMeasureNs2102.convex_measure_prop_lem_16 (hl : Hyperbolic.ConvexMeasureNs814) (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    (h : ConvexMeasureNs2102 U V) : IsLocalHomeomorph (V.Ω.domRestrict V.p) := by
  refine IsLocalHomeomorph.mk _ fun x => ?_
  obtain ⟨O, T, hO, hx, hT, hd, he⟩ := h.convex_measure_exists_lem_112 sh hU x.2
  have ha : AnalyticAt ℂ T (U.p x) :=
    analyticAt_pi_iff.2 fun i => ((hl n O hO).1 _ (differentiableOn_pi.1 hT i)).1 _ hx
  have hs : HasStrictFDerivAt T ((fderiv ℂ T (U.p x)).toContinuousLinearEquivOfDetNeZero hd :
      Space2 n →L[ℂ] Space2 n) (U.p x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ha.hasStrictFDerivAt
  obtain ⟨e, hxe, hee⟩ := h.convex_measure_prop_lem_1064 hU x
  refine ⟨(e.trans (hs.toOpenPartialHomeomorph T)).restr {y : V.Ω | T (U.p y) = V.p y}, ⟨⟨hxe, ?_⟩, ?_⟩,
    fun y hy => ?_⟩
  · have := hs.mem_toOpenPartialHomeomorph_source
    rwa [mem_preimage, OpenPartialHomeomorph.symm_symm, ← hee]
  · exact mem_interior_iff_mem_nhds.2 (preimage_coe_mem_nhds_subtype.2 he)
  · have hy' : T (U.p y) = V.p y := interior_subset (s := {y : V.Ω | T (U.p y) = V.p y}) hy.2
    change V.p y = T (e y)
    rw [← hee]
    exact hy'.symm

theorem ConvexMeasureNs2102.convex_measure_eq_lem_6268 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : ConvexMeasureNs2102 U V) (j : Fin n) :
    V.ComplexAnalyticNs154 fun x => U.p x j := by
  intro O τ hτ η hη
  obtain ⟨O', T, h_eq_hyp_4800, hx, hT, hd, he⟩ := h.convex_measure_exists_lem_112 sh hU (hτ.2.2 η hη).1
  have ht : Tendsto τ (𝓝 η) (𝓝[V.Ω] (τ η)) := tendsto_nhdsWithin_iff.2
    ⟨hτ.2.1.continuousAt (hτ.1.mem_nhds hη), mem_of_superset (hτ.1.mem_nhds hη) fun ζ hζ => (hτ.2.2 ζ hζ).1⟩
  have hc : ContinuousAt (U.p ∘ τ) η :=
    (((sh n X U hU).1 _ (h.subset (hτ.2.2 η hη).1)).mono h.subset).tendsto.comp ht
  have hs : HasFDerivAt T ((fderiv ℂ T (U.p (τ η))).toContinuousLinearEquivOfDetNeZero hd :
      Space2 n →L[ℂ] Space2 n) ((U.p ∘ τ) η) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hT.differentiableAt (h_eq_hyp_4800.mem_nhds hx)).hasFDerivAt
  have hi : ∀ᶠ ζ in 𝓝 η, T ((U.p ∘ τ) ζ) = ζ := by
    filter_upwards [ht.eventually he, hτ.1.mem_nhds hη] with ζ h₁ h₂
    exact h₁.trans (hτ.2.2 ζ h₂).2
  exact (differentiableAt_pi.1 (hs.of_local_left_inverse hc hi).differentiableAt j).differentiableWithinAt

theorem ConvexMeasureNs2102.artin_galois_prop_lem_1672 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : ConvexMeasureNs2102 U V) (hf : U.ComplexAnalyticNs154 f) : V.ComplexAnalyticNs154 f :=
  convex_measure_prop_lem_1106 (convex_measure_prop_lem_470 sh hU h.subset h.mem_nhdsWithin) rfl
    (fun j => h.convex_measure_eq_lem_6268 (U := U) sh hU j) (cont_eq_lem_334 h.subset hf)

end Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
