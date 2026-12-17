import Proofs.Convex.ConvexMeasureMvpolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V W Z : aux_sym_2191 X n} {f g J : X → ℂ}

def eventuallyNhdsDef_9 (W : aux_sym_2191 X n) : Prop :=
  ∀ x ∈ W.Ω, ∃ O σ, W.auxDef_2664 O σ ∧ W.p x ∈ O ∧ ∀ᶠ y in 𝓝[W.Ω] x, σ (W.p y) = y

theorem aux_lem_8630 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) : eventuallyNhdsDef_9 U := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := dist_eq_lem_52 sh hU hx
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  exact ⟨_, σ, hσ, mem_ball_self hr, by rwa [e] at h⟩

theorem of_nhds_lem_2 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (hs : V.Ω ⊆ U.Ω) (ho : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x) :
    eventuallyNhdsDef_9 (aux_sym_23 U V) := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := dist_eq_lem_52 sh hU (hs hx)
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  have hm : σ ⁻¹' V.Ω ∈ 𝓝 (U.p x) := by
    rw [← mem_map, nhds_eq_lem_4 sh hU hσ (mem_ball_self hr), e]
    exact ho x hx
  rw [e] at h
  refine ⟨ball (U.p x) r ∩ interior (σ ⁻¹' V.Ω), σ, ⟨isOpen_ball.inter isOpen_interior,
    hσ.2.1.mono inter_subset_left, fun ξ hξ => ⟨mem_preimage.1 (interior_subset hξ.2), (hσ.2.2 ξ hξ.1).2⟩⟩,
    ⟨mem_ball_self hr, mem_interior_iff_mem_nhds.2 hm⟩, h.filter_mono (nhdsWithin_mono _ hs)⟩

theorem aux_lem_21110 (hW : eventuallyNhdsDef_9 W) (h_step_54887 : Z.Ω = W.Ω) (hp : ∀ j, Z.aux_sym_8435 fun x => W.p x j)
    (hf : W.aux_sym_8435 f) : Z.aux_sym_8435 f := by
  intro O τ hτ ξ hξ
  have hO := hτ.1.mem_nhds hξ
  obtain ⟨O', σ, hσ, hx, h⟩ := hW (τ ξ) (h_step_54887 ▸ (hτ.2.2 ξ hξ).1)
  have ht : Tendsto τ (𝓝 ξ) (𝓝[W.Ω] (τ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt hO, mem_of_superset hO fun ζ hζ => h_step_54887 ▸ (hτ.2.2 ζ hζ).1⟩
  have hq : DifferentiableAt ℂ (fun ζ => W.p (τ ζ)) ξ :=
    differentiableAt_pi.2 fun j => (hp j O τ hτ).differentiableAt hO
  have hc := ((hf O' σ hσ).differentiableAt (hσ.1.mem_nhds hx)).comp ξ hq
  refine (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ht.eventually h] with ζ hζ
  simp only [Function.comp_apply, hζ]

theorem aux_lem_27718 (hs : V.Ω ⊆ U.Ω) (hf : U.aux_sym_8435 f) : (aux_sym_23 U V).aux_sym_8435 f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hs (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

theorem aux_lem_23037 {X' : Type} [TopologicalSpace X'] {π : X' → X} (hπ : ContinuousOn π (π ⁻¹' W.Ω)) (hf : W.aux_sym_8435 f) :
    (W.pull π).aux_sym_8435 (f ∘ π) := fun O σ hσ =>
  hf O (π ∘ σ) ⟨hσ.1, hπ.comp hσ.2.1 fun ξ hξ => (hσ.2.2 ξ hξ).1, hσ.2.2⟩

theorem nhds_ne_zero_lem (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (hf : U.aux_sym_8435 f) {x : X} (hx : x ∈ U.Ω)
    (h : f x ≠ 0) : {y ∈ U.Ω | f y ≠ 0} ∈ 𝓝[U.Ω] x := by
  exact inter_mem self_mem_nhdsWithin
    ((((sh n X U hU).2.2.2.2.2.1 f hf) x hx).eventually (isOpen_ne.mem_nhds h))

theorem aux_ne_zero_lem_272 (sh : mvpolyComplexDerivDef_4) (hU : U.auxDef_10289) (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g)
    (hf₀ : ∃ x ∈ U.Ω, f x ≠ 0) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) : ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hx, h⟩ := hg₀
  have hc := ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected f hf hf₀).1 hx
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (nhds_ne_zero_lem sh hU.1 hg hx h)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hc S hS
  exact ⟨y, hy'.1, hy'.2, (hsub ⟨hy, hy'.1⟩).2⟩

theorem ne_zero_of_complex_lem_11 (sh : mvpolyComplexDerivDef_4) (hU : U.auxDef_10289) {ι : Type} [Finite ι] {F : ι → X → ℂ}
    (hF : ∀ i, U.aux_sym_8435 (F i)) (h₀ : ∀ i, ∃ x ∈ U.Ω, F i x ≠ 0) : ∃ x ∈ U.Ω, ∀ i, F i x ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ x ∈ U.Ω, ∏ i ∈ s, F i x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hU.2.nonempty.imp fun x hx => ⟨hx, by simp⟩
    | insert i s hi ih =>
      obtain ⟨x, hx, h⟩ := aux_ne_zero_lem_272 sh hU (hF i) (prod_mem_of_complex_finset_lem_7 fun j _ => hF j) (h₀ i) ih
      exact ⟨x, hx, by rw [Finset.prod_insert hi]; exact mul_ne_zero h.1 h.2⟩
  obtain ⟨x, hx, h⟩ := key Finset.univ
  exact ⟨x, hx, fun i => Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)⟩

theorem aux_subset_lem_88 (h : U.auxDef_8378 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨g, -, e, -⟩ := h.2.2.1
  exact e ▸ sep_subset _ _

theorem nhds_mem_lem (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (h : U.auxDef_8378 V J) {x : X} (hx : x ∈ V.Ω) :
    V.Ω ∈ 𝓝[U.Ω] x := by
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact nhds_ne_zero_lem sh hU hg.1 hx.1 hx.2

theorem aux_lem_23835 (h : U.auxDef_8378 V J) (i : Fin n) : (aux_sym_23 U V).aux_sym_8435 fun x => V.p x i := by
  have hs := aux_subset_lem_88 h
  obtain ⟨g, hg, e, hi⟩ := h.2.2.1
  obtain ⟨f, hf, hfg⟩ := hi i
  have aux_sym_8036 : ∀ x ∈ V.Ω, g x ≠ 0 := fun x hx => (e.subset hx).2
  refine aux_lem_27348 (aux_sym_8660 (aux_lem_27718 hs hf.1) (aux_lem_14905 (aux_lem_27718 hs hg.1) aux_sym_8036)) fun x hx => ?_
  exact (mul_inv_eq_iff_eq_mul₀ (aux_sym_8036 x hx)).2 (hfg x hx).symm

theorem aux_subset_lem_3 (sh : mvpolyComplexDerivDef_4) (hU : U.auxDef_10289) (h : U.auxDef_8378 V J) :
    U.Ω ⊆ closure V.Ω := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).1

theorem measure_eq_zero_lem (sh : mvpolyComplexDerivDef_4) (hU : U.auxDef_10289) (h : U.auxDef_8378 V J) :
    volume (U.p '' (U.Ω \ V.Ω)) = 0 := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  refine measure_mono_null (image_mono fun y hy => ?_)
    ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).2
  exact ⟨hy.1, by_contra fun aux_sym_8036 => hy.2 ⟨hy.1, aux_sym_8036⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
