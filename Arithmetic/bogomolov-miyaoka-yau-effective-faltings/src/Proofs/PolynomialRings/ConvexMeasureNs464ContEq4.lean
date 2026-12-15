import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRings960
import Proofs.PolynomialRings.MatrixLinearNs116SplittingPolynomialRingsSplitting

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs464
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem cont_eq_lem_4 (hU : U.IsMvpolyPolyAbsNeZeroPred2) : ContinuousOn U.p U.Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  exact fun x => hU.2.2.1.continuousAt (hU.2.1 x x.2)

private theorem matrix_eq_of_inj_lem (hU : U.IsMvpolyPolyAbsNeZeroPred2) {x : X} (hx : x ∈ U.Ω) :
    ∃ τ : Space2 n → X, ∀ᶠ y in 𝓝[U.Ω] x, τ (U.p y) = y := by
  obtain ⟨O, τ, hO, hτ, e⟩ := polynomial_rings_exists_lem_234 hU.2.2.1 (hU.2.1 x hx)
  have h := hτ.polynomial_rings_eventually_lem_42 ⟨⟨x, hx⟩, rfl⟩ hO
  rw [e] at h
  refine ⟨fun ζ => τ ⟨⟨x, hx⟩, rfl⟩ ζ, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact h.mono fun y hy => congrArg Subtype.val hy.2

theorem polynomial_rings_eventually_lem_38 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {O : Set (Space2 n)} {σ : Space2 n → X} (h : U.IsDiffOnDiffMemPred O σ)
    {ξ : Space2 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x := by
  obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
  obtain ⟨τ, hτ⟩ := matrix_eq_of_inj_lem hU hx
  have h1 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    simpa only [ContinuousWithinAt, hp] using cont_eq_lem_4 hU _ hx
  have h2 := (tendsto_prop_lem_10 h hξ).comp h1
  filter_upwards [hτ, h2.eventually hτ, h1.eventually (h.1.mem_nhds hξ)] with x e e' hO
  rw [Function.comp_apply, (h.2.2 _ hO).2] at e'
  exact e'.symm.trans e

theorem mvpoly_poly_ne_zero_lem_114 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ξ : Space2 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : U.abs_le_lem_6 ξ → Space2 n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.IsDiffOnDiffMemPred (ball ξ r) (σ i) ∧ σ i ξ = i) ∧
        ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.abs_le_lem_6 ζ) := by
  obtain ⟨O, τ, h_mem_hyp_2202, hτ, e⟩ := polynomial_rings_exists_lem_234 hU.2.2.1 hξ
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hτ.isOpen.inter (mvpoly_poly_abs_exists_lem_8 U.Δ)) ξ ⟨h_mem_hyp_2202, hξ⟩
  let j : U.abs_le_lem_6 ξ → U.Ω.domRestrict U.p ⁻¹' {ξ} := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
  have hs : ∀ i, U.IsDiffOnDiffMemPred (ball ξ r) fun ζ => τ (j i) ζ := fun i =>
    ⟨isOpen_ball, continuous_subtype_val.comp_continuousOn ((hτ.continuousOn _).mono fun _ hζ => (hb hζ).1),
      fun ζ hζ => ⟨(τ (j i) ζ).2, hτ.polynomial_rings_eq_lem_16 _ (hb hζ).1⟩⟩
  refine ⟨r, hr, fun i ζ => τ (j i) ζ, fun ζ hζ => (hb hζ).2, fun i => ⟨hs i, congrArg Subtype.val (e (j i))⟩,
    fun ζ hζ => ⟨fun i _ => (hs i).2.2 ζ hζ, fun i _ i' _ hi => ?_, fun x hx => ?_⟩⟩
  · have := (hτ.bijOn ζ (hb hζ).1).injOn (mem_univ (j i)) (mem_univ (j i')) (Subtype.ext hi)
    exact Subtype.ext (congrArg (fun y => y.1.1) this)
  · obtain ⟨i, -, hi⟩ := (hτ.bijOn ζ (hb hζ).1).surjOn (show (⟨x, hx.1⟩ : U.Ω) ∈ _ from hx.2)
    exact ⟨⟨i.1.1, i.1.2, i.2⟩, mem_univ _, congrArg Subtype.val hi⟩

theorem diff_on_diff_iff_lem (hU : U.IsMvpolyPolyAbsNeZeroPred2) (f : X → ℂ) : U.ComplexAnalyticNs154 f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.IsDiffOnDiffMemPred O σ ∧ U.p x ∈ O ∧
    σ (U.p x) = x ∧ DifferentiableOn ℂ (f ∘ σ) O := by
  constructor
  · intro hf x hx
    obtain ⟨r, hr, σ, -, hσ, -⟩ := mvpoly_poly_ne_zero_lem_114 hU (hU.2.1 x hx)
    obtain ⟨hs, e⟩ := hσ ⟨x, hx, rfl⟩
    exact ⟨_, _, hs, mem_ball_self hr, e, hf _ _ hs⟩
  · intro H O σ h ξ hξ
    obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
    obtain ⟨O', σ', h', h_eq_hyp_4800, e, hd⟩ := H _ hx
    rw [hp] at h_eq_hyp_4800 e
    have h1 := polynomial_rings_eventually_lem_38 hU h' h_eq_hyp_4800
    rw [e] at h1
    refine ((hd.differentiableAt (h'.1.mem_nhds h_eq_hyp_4800)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(tendsto_prop_lem_10 h hξ).eventually h1, h.1.mem_nhds hξ] with ζ hζ hO
    rw [(h.2.2 ζ hO).2] at hζ
    simp only [Function.comp_apply, hζ]

theorem cont_eq_lem_382 (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) : ContinuousOn f U.Ω := by
  intro x hx
  obtain ⟨O, σ, h, hO, e, hd⟩ := (diff_on_diff_iff_lem hU f).1 hf x hx
  have h1 := polynomial_rings_eventually_lem_38 hU h hO
  rw [e] at h1
  have h2 := (hd.continuousOn.continuousAt (h.1.mem_nhds hO)).comp_continuousWithinAt (cont_eq_lem_4 hU x hx)
  refine h2.congr_of_eventuallyEq (h1.mono fun y hy => ?_) ?_
  · simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, e]

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs464
