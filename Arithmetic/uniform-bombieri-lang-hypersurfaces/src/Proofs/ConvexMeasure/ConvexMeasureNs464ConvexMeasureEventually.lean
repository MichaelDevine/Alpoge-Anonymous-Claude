import Proofs.PolynomialRings.ConvexMeasureNs464ContEq4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs464
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

private theorem convex_measure_eventually_lem_168 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} {σ : Space2 n → X}
    (h : U.IsDiffOnDiffMemPred O σ) {ξ : Space2 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), U.p x ∈ O ∧ σ (U.p x) = x := by
  refine Eventually.and ?_ (polynomial_rings_eventually_lem_38 hU h hξ)
  exact (cont_eq_lem_4 hU _ (h.2.2 ξ hξ).1).eventually (h.1.mem_nhds ((h.2.2 ξ hξ).2.symm ▸ hξ))

private theorem convex_measure_exists_of_abs_lem_2 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} {σ : Space2 n → X}
    (h : U.IsDiffOnDiffMemPred O σ) {ξ : Space2 n} (hξ : ξ ∈ O) {f : X → ℂ} (hx : σ ξ ∈ closure {x ∈ U.Ω | f x ≠ 0}) :
    ∃ ζ ∈ O, (f ∘ σ) ζ ≠ 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, hy, hy'⟩ := (((convex_measure_eventually_lem_168 hU h hξ).filter_mono
    (nhdsWithin_mono _ (sep_subset _ fun x => f x ≠ 0))).and self_mem_nhdsWithin).exists
  exact ⟨U.p y, hy.1, by rw [Function.comp_apply, hy.2]; exact hy'.2⟩

theorem abs_ne_zero_lem_20 (IsSchemesCurvesNeZeroPred10 : SchemesCurvesNs708) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hc : IsPreconnected U.Ω) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    (coeff_ne_zero_of_val_lem : ∃ x ∈ U.Ω, f x ≠ 0) : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} := by
  have := isPreconnected_iff_preconnectedSpace.1 hc
  obtain ⟨x₀, hx₀⟩ := coeff_ne_zero_of_val_lem
  have hopen : IsOpen (Subtype.val ⁻¹' closure {x ∈ U.Ω | f x ≠ 0} : Set U.Ω) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨r, hr, σ, -, hσ, -⟩ := mvpoly_poly_ne_zero_lem_114 hU (hU.2.1 x x.2)
    obtain ⟨hs, e⟩ := hσ ⟨x, x.2, rfl⟩
    have hm := mem_ball_self (x := U.p x) hr
    have hd := (IsSchemesCurvesNeZeroPred10 n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ hs)
      (convex_measure_exists_of_abs_lem_2 hU hs hm (by rw [e]; exact hx))).1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := convex_measure_eventually_lem_168 hU hs hm
    rw [e, nhdsWithin_eq_map_subtype_coe x.2] at matrix_linear_eq_of_mvpoly_poly_lem_12
    filter_upwards [mem_map.1 matrix_linear_eq_of_mvpoly_poly_lem_12] with y hy
    have h := ((hs.2.1 _ hy.1).mono (sep_subset _ _)).mem_closure (hd hy.1)
      (t := {x ∈ U.Ω | f x ≠ 0}) fun ζ hζ => ⟨(hs.2.2 ζ hζ.1).1, hζ.2⟩
    rwa [hy.2] at h
  have h := IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hopen⟩
    ⟨⟨x₀, hx₀.1⟩, subset_closure hx₀⟩
  exact fun x hx => h.ge (mem_univ (⟨x, hx⟩ : U.Ω))

theorem abs_eq_zero_lem_376 (IsSchemesCurvesNeZeroPred10 : SchemesCurvesNs708) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f)
    (hd : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0}) : volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0 := by
  refine measure_null_of_locally_null _ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := mvpoly_poly_ne_zero_lem_114 hU (hU.2.1 x hx.1)
  have := (hU.2.2.2 (U.p x)).to_subtype
  have hm := mem_ball_self (x := U.p x) hr
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr), measure_mono_null
    (t := ⋃ i, {ζ ∈ ball (U.p x) r | (f ∘ σ i) ζ = 0}) ?_ (measure_iUnion_null fun i => ?_)⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
    obtain ⟨i, -, hi⟩ := (hb _ hyb).surjOn (show y ∈ U.abs_le_lem_6 (U.p y) from ⟨hy.1, rfl⟩)
    exact mem_iUnion.2 ⟨i, hyb, (congrArg f hi).trans hy.2⟩
  · exact (IsSchemesCurvesNeZeroPred10 n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ (hσ i).1)
      (convex_measure_exists_of_abs_lem_2 hU (hσ i).1 hm (hd ((hσ i).1.2.2 _ hm).1))).2.1

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs464
