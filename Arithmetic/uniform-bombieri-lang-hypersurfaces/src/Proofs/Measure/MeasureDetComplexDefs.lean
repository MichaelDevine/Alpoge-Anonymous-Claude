import Proofs.Measure.MeasureComplexDeriv7

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : aux_sym_2191 X n} {f : X → ℂ}

structure AuxNs6535 (U V : aux_sym_2191 X n) : Prop where
  subset : V.Ω ⊆ U.Ω
  mem_nhdsWithin : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x
  fld_940 : ∀ i, (aux_sym_23 U V).aux_sym_8435 fun x => V.p x i
  det_ne_zero : ∀ O σ, U.auxDef_2664 O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det ≠ 0

theorem AuxNs6535.aux_lem_7012 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (h : AuxNs6535 U V) {x : X} (hx : x ∈ V.Ω) :
    ∃ (O : Set (AuxStruct22 n)) (T : AuxStruct22 n → AuxStruct22 n), IsOpen O ∧ U.p x ∈ O ∧ DifferentiableOn ℂ T O ∧
      (fderiv ℂ T (U.p x)).det ≠ 0 ∧ ∀ᶠ y in 𝓝[V.Ω] x, T (U.p y) = V.p y := by
  obtain ⟨O, σ, hσ, hO, he⟩ := of_nhds_lem_2 sh hU h.subset h.mem_nhdsWithin x hx
  have h_step_21001 : U.auxDef_2664 O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.subset (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩
  refine ⟨O, V.p ∘ σ, hσ.1, hO, differentiableOn_pi.2 fun i => h.fld_940 i O σ hσ,
    h.det_ne_zero O σ h_step_21001 _ hO (hσ.2.2 _ hO).1, he.mono fun y hy => ?_⟩
  exact congrArg V.p hy

theorem AuxNs6535.aux_lem_20440 (hU : U.mvpolyEvalDef_9) (h : AuxNs6535 U V) :
    IsLocalHomeomorph (V.Ω.domRestrict U.p) := by
  have hi : IsOpenEmbedding (inclusion h.subset) := .inclusion h.subset (isOpen_iff_mem_nhds.2 fun x hx =>
    preimage_coe_mem_nhds_subtype.2 (h.mem_nhdsWithin x hx))
  have hp : IsLocalHomeomorph (U.Ω.domRestrict U.p) := fun x => hU.2.2.1.isLocalHomeomorphOn x (hU.2.1 x x.2)
  exact hp.comp hi.isLocalHomeomorph

theorem AuxNs6535.aux_lem_355 (hl : AuxNs5459.AuxNs2591) (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9)
    (h : AuxNs6535 U V) : IsLocalHomeomorph (V.Ω.domRestrict V.p) := by
  refine IsLocalHomeomorph.mk _ fun x => ?_
  obtain ⟨O, T, hO, hx, hT, hd, he⟩ := h.aux_lem_7012 sh hU x.2
  have ha : AnalyticAt ℂ T (U.p x) :=
    analyticAt_pi_iff.2 fun i => ((hl n O hO).1 _ (differentiableOn_pi.1 hT i)).1 _ hx
  have hs : HasStrictFDerivAt T ((fderiv ℂ T (U.p x)).toContinuousLinearEquivOfDetNeZero hd :
      AuxStruct22 n →L[ℂ] AuxStruct22 n) (U.p x) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact ha.hasStrictFDerivAt
  obtain ⟨e, hxe, hee⟩ := h.aux_lem_20440 hU x
  refine ⟨(e.trans (hs.toOpenPartialHomeomorph T)).restr {y : V.Ω | T (U.p y) = V.p y}, ⟨⟨hxe, ?_⟩, ?_⟩,
    fun y hy => ?_⟩
  · have := hs.mem_toOpenPartialHomeomorph_source
    rwa [mem_preimage, OpenPartialHomeomorph.symm_symm, ← hee]
  · exact mem_interior_iff_mem_nhds.2 (preimage_coe_mem_nhds_subtype.2 he)
  · have hy' : T (U.p y) = V.p y := interior_subset (s := {y : V.Ω | T (U.p y) = V.p y}) hy.2
    change V.p y = T (e y)
    rw [← hee]
    exact hy'.symm

theorem AuxNs6535.aux_lem_27270 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (h : AuxNs6535 U V) (j : Fin n) :
    V.aux_sym_8435 fun x => U.p x j := by
  intro O τ hτ η hη
  obtain ⟨O', T, h_step_27837, hx, hT, hd, he⟩ := h.aux_lem_7012 sh hU (hτ.2.2 η hη).1
  have ht : Tendsto τ (𝓝 η) (𝓝[V.Ω] (τ η)) := tendsto_nhdsWithin_iff.2
    ⟨hτ.2.1.continuousAt (hτ.1.mem_nhds hη), mem_of_superset (hτ.1.mem_nhds hη) fun ζ hζ => (hτ.2.2 ζ hζ).1⟩
  have hc : ContinuousAt (U.p ∘ τ) η :=
    (((sh n X U hU).1 _ (h.subset (hτ.2.2 η hη).1)).mono h.subset).tendsto.comp ht
  have hs : HasFDerivAt T ((fderiv ℂ T (U.p (τ η))).toContinuousLinearEquivOfDetNeZero hd :
      AuxStruct22 n →L[ℂ] AuxStruct22 n) ((U.p ∘ τ) η) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hT.differentiableAt (h_step_27837.mem_nhds hx)).hasFDerivAt
  have hi : ∀ᶠ ζ in 𝓝 η, T ((U.p ∘ τ) ζ) = ζ := by
    filter_upwards [ht.eventually he, hτ.1.mem_nhds hη] with ζ h₁ h₂
    exact h₁.trans (hτ.2.2 ζ h₂).2
  exact (differentiableAt_pi.1 (hs.of_local_left_inverse hc hi).differentiableAt j).differentiableWithinAt

theorem AuxNs6535.aux_sym_5811 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (h : AuxNs6535 U V) (hf : U.aux_sym_8435 f) : V.aux_sym_8435 f :=
  aux_lem_21110 (of_nhds_lem_2 sh hU h.subset h.mem_nhdsWithin) rfl
    (fun j => h.aux_lem_27270 (U := U) sh hU j) (aux_lem_27718 h.subset hf)

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
