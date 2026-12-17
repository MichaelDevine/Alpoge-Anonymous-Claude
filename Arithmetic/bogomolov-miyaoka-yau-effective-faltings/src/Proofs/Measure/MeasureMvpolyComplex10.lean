import Proofs.Measure.MeasureMvpolyComplex12
import Proofs.Measure.MeasureMvpolyEventuallyDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1581
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem continuous_lem_2 (hU : U.mvpolyEvalDef_9) : ContinuousOn U.p U.Ω := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  exact fun x => hU.2.2.1.continuousAt (hU.2.1 x x.2)

private theorem aux_eq_lem_40 (hU : U.mvpolyEvalDef_9) {x : X} (hx : x ∈ U.Ω) :
    ∃ τ : AuxStruct22 n → X, ∀ᶠ y in 𝓝[U.Ω] x, τ (U.p y) = y := by
  obtain ⟨O, τ, hO, hτ, e⟩ := aux_eq_lem_4354 hU.2.2.1 (hU.2.1 x hx)
  have h := hτ.eventually_nhds_eq_lem_7 ⟨⟨x, hx⟩, rfl⟩ hO
  rw [e] at h
  refine ⟨fun ζ => τ ⟨⟨x, hx⟩, rfl⟩ ζ, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact h.mono fun y hy => congrArg Subtype.val hy.2

theorem eventually_nhds_eq_lem_6 (hU : U.mvpolyEvalDef_9) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (h : U.auxDef_2664 O σ)
    {ξ : AuxStruct22 n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x := by
  obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
  obtain ⟨τ, hτ⟩ := aux_eq_lem_40 hU hx
  have h1 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    simpa only [ContinuousWithinAt, hp] using continuous_lem_2 hU _ hx
  have h2 := (tendsto_nhds_lem_72 h hξ).comp h1
  filter_upwards [hτ, h2.eventually hτ, h1.eventually (h.1.mem_nhds hξ)] with x e e' hO
  rw [Function.comp_apply, (h.2.2 _ hO).2] at e'
  exact e'.symm.trans e

theorem mvpoly_dist_ne_zero_lem (hU : U.mvpolyEvalDef_9) {ξ : AuxStruct22 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : U.aux_sym_124 ξ → AuxStruct22 n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.auxDef_2664 (ball ξ r) (σ i) ∧ σ i ξ = i) ∧
        ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.aux_sym_124 ζ) := by
  obtain ⟨O, τ, h_step_28739, hτ, e⟩ := aux_eq_lem_4354 hU.2.2.1 hξ
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hτ.isOpen.inter (mvpoly_eval_ne_zero_of_complex_lem_9 U.Δ)) ξ ⟨h_step_28739, hξ⟩
  let j : U.aux_sym_124 ξ → U.Ω.domRestrict U.p ⁻¹' {ξ} := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
  have hs : ∀ i, U.auxDef_2664 (ball ξ r) fun ζ => τ (j i) ζ := fun i =>
    ⟨isOpen_ball, continuous_subtype_val.comp_continuousOn ((hτ.continuousOn _).mono fun _ hζ => (hb hζ).1),
      fun ζ hζ => ⟨(τ (j i) ζ).2, hτ.aux_eq_lem_23 _ (hb hζ).1⟩⟩
  refine ⟨r, hr, fun i ζ => τ (j i) ζ, fun ζ hζ => (hb hζ).2, fun i => ⟨hs i, congrArg Subtype.val (e (j i))⟩,
    fun ζ hζ => ⟨fun i _ => (hs i).2.2 ζ hζ, fun i _ i' _ hi => ?_, fun x hx => ?_⟩⟩
  · have := (hτ.bijOn ζ (hb hζ).1).injOn (mem_univ (j i)) (mem_univ (j i')) (Subtype.ext hi)
    exact Subtype.ext (congrArg (fun y => y.1.1) this)
  · obtain ⟨i, -, hi⟩ := (hτ.bijOn ζ (hb hζ).1).surjOn (show (⟨x, hx.1⟩ : U.Ω) ∈ _ from hx.2)
    exact ⟨⟨i.1.1, i.1.2, i.2⟩, mem_univ _, congrArg Subtype.val hi⟩

theorem complex_deriv_iff_lem_4 (hU : U.mvpolyEvalDef_9) (f : X → ℂ) : U.aux_sym_8435 f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.auxDef_2664 O σ ∧ U.p x ∈ O ∧
    σ (U.p x) = x ∧ DifferentiableOn ℂ (f ∘ σ) O := by
  constructor
  · intro hf x hx
    obtain ⟨r, hr, σ, -, hσ, -⟩ := mvpoly_dist_ne_zero_lem hU (hU.2.1 x hx)
    obtain ⟨hs, e⟩ := hσ ⟨x, hx, rfl⟩
    exact ⟨_, _, hs, mem_ball_self hr, e, hf _ _ hs⟩
  · intro H O σ h ξ hξ
    obtain ⟨hx, hp⟩ := h.2.2 ξ hξ
    obtain ⟨O', σ', h', h_step_27837, e, hd⟩ := H _ hx
    rw [hp] at h_step_27837 e
    have h1 := eventually_nhds_eq_lem_6 hU h' h_step_27837
    rw [e] at h1
    refine ((hd.differentiableAt (h'.1.mem_nhds h_step_27837)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(tendsto_nhds_lem_72 h hξ).eventually h1, h.1.mem_nhds hξ] with ζ hζ hO
    rw [(h.2.2 ζ hO).2] at hζ
    simp only [Function.comp_apply, hζ]

theorem continuous_of_complex_lem_45 (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.aux_sym_8435 f) : ContinuousOn f U.Ω := by
  intro x hx
  obtain ⟨O, σ, h, hO, e, hd⟩ := (complex_deriv_iff_lem_4 hU f).1 hf x hx
  have h1 := eventually_nhds_eq_lem_6 hU h hO
  rw [e] at h1
  have h2 := (hd.continuousOn.continuousAt (h.1.mem_nhds hO)).comp_continuousWithinAt (continuous_lem_2 hU x hx)
  refine h2.congr_of_eventuallyEq (h1.mono fun y hy => ?_) ?_
  · simp only [Function.comp_apply, hy]
  · simp only [Function.comp_apply, e]

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs1581
