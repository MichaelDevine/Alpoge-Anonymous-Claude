import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V W Z : MatrixLinearNs626 X n} {f g J : X → ℂ}

def IsConvexMeasureEventuallyPred30 (W : MatrixLinearNs626 X n) : Prop :=
  ∀ x ∈ W.Ω, ∃ O σ, W.IsDiffOnDiffMemPred O σ ∧ W.p x ∈ O ∧ ∀ᶠ y in 𝓝[W.Ω] x, σ (W.p y) = y

theorem convex_measure_eq_lem_2014 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) : IsConvexMeasureEventuallyPred30 U := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := convex_measure_exists_lem_188 sh hU hx
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  exact ⟨_, σ, hσ, mem_ball_self hr, by rwa [e] at h⟩

theorem convex_measure_prop_lem_470 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hs : V.Ω ⊆ U.Ω) (ho : ∀ x ∈ V.Ω, V.Ω ∈ 𝓝[U.Ω] x) :
    IsConvexMeasureEventuallyPred30 (core_arithmetic_prop_lem_2 U V) := by
  intro x hx
  obtain ⟨r, hr, σ, hσ, e⟩ := convex_measure_exists_lem_188 sh hU (hs hx)
  have h := (sh n X U hU).2.2.2.1 _ σ hσ _ (mem_ball_self hr)
  have hm : σ ⁻¹' V.Ω ∈ 𝓝 (U.p x) := by
    rw [← mem_map, convex_measure_eq_lem_6402 sh hU hσ (mem_ball_self hr), e]
    exact ho x hx
  rw [e] at h
  refine ⟨ball (U.p x) r ∩ interior (σ ⁻¹' V.Ω), σ, ⟨isOpen_ball.inter isOpen_interior,
    hσ.2.1.mono inter_subset_left, fun ξ hξ => ⟨mem_preimage.1 (interior_subset hξ.2), (hσ.2.2 ξ hξ.1).2⟩⟩,
    ⟨mem_ball_self hr, mem_interior_iff_mem_nhds.2 hm⟩, h.filter_mono (nhdsWithin_mono _ hs)⟩

theorem convex_measure_prop_lem_1106 (hW : IsConvexMeasureEventuallyPred30 W) (h_step_hyp_61992 : Z.Ω = W.Ω) (hp : ∀ j, Z.ComplexAnalyticNs154 fun x => W.p x j)
    (hf : W.ComplexAnalyticNs154 f) : Z.ComplexAnalyticNs154 f := by
  intro O τ hτ ξ hξ
  have hO := hτ.1.mem_nhds hξ
  obtain ⟨O', σ, hσ, hx, h⟩ := hW (τ ξ) (h_step_hyp_61992 ▸ (hτ.2.2 ξ hξ).1)
  have ht : Tendsto τ (𝓝 ξ) (𝓝[W.Ω] (τ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt hO, mem_of_superset hO fun ζ hζ => h_step_hyp_61992 ▸ (hτ.2.2 ζ hζ).1⟩
  have hq : DifferentiableAt ℂ (fun ζ => W.p (τ ζ)) ξ :=
    differentiableAt_pi.2 fun j => (hp j O τ hτ).differentiableAt hO
  have hc := ((hf O' σ hσ).differentiableAt (hσ.1.mem_nhds hx)).comp ξ hq
  refine (hc.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ht.eventually h] with ζ hζ
  simp only [Function.comp_apply, hζ]

theorem cont_eq_lem_334 (hs : V.Ω ⊆ U.Ω) (hf : U.ComplexAnalyticNs154 f) : (core_arithmetic_prop_lem_2 U V).ComplexAnalyticNs154 f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hs (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

theorem matrix_linear_eq_lem_9738 {X' : Type} [TopologicalSpace X'] {π : X' → X} (hπ : ContinuousOn π (π ⁻¹' W.Ω)) (hf : W.ComplexAnalyticNs154 f) :
    (W.pull π).ComplexAnalyticNs154 (f ∘ π) := fun O σ hσ =>
  hf O (π ∘ σ) ⟨hσ.1, hπ.comp hσ.2.1 fun ξ hξ => (hσ.2.2 ξ hξ).1, hσ.2.2⟩

theorem abs_ne_zero_lem_270 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hf : U.ComplexAnalyticNs154 f) {x : X} (hx : x ∈ U.Ω)
    (h : f x ≠ 0) : {y ∈ U.Ω | f y ≠ 0} ∈ 𝓝[U.Ω] x := by
  exact inter_mem self_mem_nhdsWithin
    ((((sh n X U hU).2.2.2.2.2.1 f hf) x hx).eventually (isOpen_ne.mem_nhds h))

theorem core_arithmetic_exists_lem_340 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMatrixLinearEqPred1430) (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g)
    (hf₀ : ∃ x ∈ U.Ω, f x ≠ 0) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) : ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨x, hx, h⟩ := hg₀
  have hc := ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected f hf hf₀).1 hx
  obtain ⟨S, hS, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (abs_ne_zero_lem_270 sh hU.1 hg hx h)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hc S hS
  exact ⟨y, hy'.1, hy'.2, (hsub ⟨hy, hy'.1⟩).2⟩

theorem convex_measure_exists_lem_124 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMatrixLinearEqPred1430) {ι : Type} [Finite ι] {F : ι → X → ℂ}
    (hF : ∀ i, U.ComplexAnalyticNs154 (F i)) (h₀ : ∀ i, ∃ x ∈ U.Ω, F i x ≠ 0) : ∃ x ∈ U.Ω, ∀ i, F i x ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ x ∈ U.Ω, ∏ i ∈ s, F i x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact hU.2.nonempty.imp fun x hx => ⟨hx, by simp⟩
    | insert i s hi ih =>
      obtain ⟨x, hx, h⟩ := core_arithmetic_exists_lem_340 sh hU (hF i) (prod_mem_lem_152 fun j _ => hF j) (h₀ i) ih
      exact ⟨x, hx, by rw [Finset.prod_insert hi]; exact mul_ne_zero h.1 h.2⟩
  obtain ⟨x, hx, h⟩ := key Finset.univ
  exact ⟨x, hx, fun i => Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)⟩

theorem convex_measure_subset_lem_22 (h : U.IsCoeffEqZeroPred6 V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨g, -, e, -⟩ := h.2.2.1
  exact e ▸ sep_subset _ _

theorem convex_measure_mem_lem_224 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : U.IsCoeffEqZeroPred6 V J) {x : X} (hx : x ∈ V.Ω) :
    V.Ω ∈ 𝓝[U.Ω] x := by
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact abs_ne_zero_lem_270 sh hU hg.1 hx.1 hx.2

theorem convex_measure_eq_lem_5380 (h : U.IsCoeffEqZeroPred6 V J) (i : Fin n) : (core_arithmetic_prop_lem_2 U V).ComplexAnalyticNs154 fun x => V.p x i := by
  have hs := convex_measure_subset_lem_22 h
  obtain ⟨g, hg, e, hi⟩ := h.2.2.1
  obtain ⟨f, hf, hfg⟩ := hi i
  have coeff_ne_zero_of_val_lem : ∀ x ∈ V.Ω, g x ≠ 0 := fun x hx => (e.subset hx).2
  refine mvpoly_poly_exists_lem_254 (schemes_curves_prop_of_matrix_lem_10 (cont_eq_lem_334 hs hf.1) (prod_mem_lem_170 (cont_eq_lem_334 hs hg.1) coeff_ne_zero_of_val_lem)) fun x hx => ?_
  exact (mul_inv_eq_iff_eq_mul₀ (coeff_ne_zero_of_val_lem x hx)).2 (hfg x hx).symm

theorem convex_measure_subset_lem (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMatrixLinearEqPred1430) (h : U.IsCoeffEqZeroPred6 V J) :
    U.Ω ⊆ closure V.Ω := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  exact ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).1

theorem convex_measure_eq_zero_lem_674 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMatrixLinearEqPred1430) (h : U.IsCoeffEqZeroPred6 V J) :
    volume (U.p '' (U.Ω \ V.Ω)) = 0 := by
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, e, -⟩ := h.2.2.1
  rw [e] at hx ⊢
  refine measure_mono_null (image_mono fun y hy => ?_)
    ((sh n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x, hx⟩).2
  exact ⟨hy.1, by_contra fun coeff_ne_zero_of_val_lem => hy.2 ⟨hy.1, coeff_ne_zero_of_val_lem⟩⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
