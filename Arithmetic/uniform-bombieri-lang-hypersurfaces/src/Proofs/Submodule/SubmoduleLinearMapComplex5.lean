import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

variable {X : Type} {n : ℕ}

private theorem indicator_of_complex_lem [TopologicalSpace X] {U : aux_sym_2191 X n} {f : X → ℂ} (hf : U.aux_sym_8435 f) : U.aux_sym_8435 (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp [Function.comp, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private theorem complex_compact_eq_zero_lem (Ω : Set X) (w : X → ℝ) :
    IsCompact {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} := by
  have hpi : {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} =
      Set.pi univ fun x => {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} := by
    ext f; simp
  rw [hpi]
  refine isCompact_univ_pi fun x => ?_
  by_cases hx : x ∈ Ω
  · have h_step_10179 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {z : ℂ | ‖z‖ ^ 2 ≤ w x} := by
      ext z; simp [hx]
    rw [h_step_10179]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √(w x))).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← abs_norm]
    exact Real.abs_le_sqrt hz
  · have h_step_10179 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {0} := by
      ext z; simp [hx]
    rw [h_step_10179]
    exact isCompact_singleton

theorem aux_lem_12810 : auxDef_667 := by
  classical
  intro aux_sym_8186 n X _ U φ G A C hU hφ hG hA h_step_12170 x₀ hx₀
  obtain ⟨h_step_6873, h_step_12999⟩ := hx₀
  set W := Submodule.span ℂ (U.aux_decl_379 φ)
  have h_step_5205 : (W : Set (X → ℂ)) = U.aux_decl_379 φ := (aux_sym_8186.mass n X U hU).2.2.1 φ
  have : FiniteDimensional ℂ W := ((aux_sym_8186.fld_1041 n X U hU).2 φ hφ).2.1
  have hcont : ∀ f, U.aux_sym_8435 f → ContinuousOn f U.Ω := (aux_sym_8186.aux_sym_8886 n X U hU).2.2.2.2.2.1
  choose! f hfhol h_step_33855 hfG using h_step_12170
  set F : X → X → ℂ := fun x => U.Ω.indicator (f x)
  have h_step_5656 : ∀ x ∈ A, F x ∈ W := fun x hx => Submodule.subset_span
    ⟨indicator_of_complex_lem (hfhol x hx), fun y hy => Set.indicator_of_notMem hy _,
      C, fun y hy => by simp only [F, Set.indicator_of_mem hy]; exact h_step_33855 x hx y hy⟩
  have : (𝓝[A] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h_step_12999
  set u := Ultrafilter.of (𝓝[A] x₀)
  have hu : (u : Filter X) ≤ 𝓝[A] x₀ := Ultrafilter.of_le _
  have h_step_33724 : ∀ᶠ x in (u : Filter X), x ∈ A := hu self_mem_nhdsWithin
  have h_step_54074 : (u : Filter X) ≤ 𝓝[U.Ω] x₀ := hu.trans (nhdsWithin_mono _ hA)
  obtain ⟨g, h_step_18697, hg⟩ := (complex_compact_eq_zero_lem U.Ω fun y => C * Real.exp (φ y)).ultrafilter_le_nhds
    (u.map F) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact h_step_33724.mono fun x hx y => ⟨fun hy => by simp only [F, Set.indicator_of_mem hy]; exact h_step_33855 x hx y hy,
        fun hy => Set.indicator_of_notMem hy _⟩)
  have hFg : Tendsto F u (𝓝 g) := by rwa [Ultrafilter.coe_map] at hg
  have h_step_11129 : g ∈ W := (Submodule.closed_of_finiteDimensional W).mem_of_tendsto hFg (h_step_33724.mono h_step_5656)
  set F' : X → W := fun x => if hx : x ∈ A then ⟨F x, h_step_5656 x hx⟩ else 0
  have hF' : Tendsto F' u (𝓝 ⟨g, h_step_11129⟩) := by
    refine tendsto_subtype_rng.2 (hFg.congr' (h_step_33724.mono fun x hx => ?_))
    simp [F', hx]
  set b := Module.finBasis ℂ W
  have aux_sym_4200 : ∀ (h : W) (y : X), (h : X → ℂ) y = ∑ i, b.equivFun h i * (b i : X → ℂ) y := by
    intro h y
    have hsum := congrArg (fun k : W => (k : X → ℂ) y) (b.sum_equivFun h)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    exact hsum.symm
  have hc : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
  have hdiag : Tendsto (fun x => ((F' x : W) : X → ℂ) x) u (𝓝 (g x₀)) := by
    have hsum : Tendsto (fun x => ∑ i, b.equivFun (F' x) i * (b i : X → ℂ) x) u
        (𝓝 (∑ i, b.equivFun ⟨g, h_step_11129⟩ i * (b i : X → ℂ) x₀)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ ?_
      · exact ((continuous_apply i).comp hc).continuousAt.tendsto.comp hF'
      · have aux_sym_6026 : (b i : X → ℂ) ∈ U.aux_decl_379 φ := h_step_5205 ▸ (b i).2
        exact ((hcont _ aux_sym_6026.1) x₀ h_step_6873).tendsto.mono_left h_step_54074
    rw [show g x₀ = _ from aux_sym_4200 ⟨g, h_step_11129⟩ x₀]
    exact hsum.congr fun x => (aux_sym_4200 _ _).symm
  refine ⟨g, (show g ∈ U.aux_decl_379 φ from h_step_5205 ▸ h_step_11129).1, fun x hx => (h_step_18697 x).1 hx, ?_⟩
  have h_step_6257 : Tendsto G u (𝓝 (G x₀)) := (hG x₀ h_step_6873).tendsto.mono_left h_step_54074
  have hsq : Tendsto (fun x => ‖((F' x : W) : X → ℂ) x‖ ^ 2) u (𝓝 (‖g x₀‖ ^ 2)) := hdiag.norm.pow 2
  refine le_of_tendsto_of_tendsto h_step_6257 hsq (h_step_33724.mono fun x hx => ?_)
  simp only [F', dite_eq_left, hx, F, Set.indicator_of_mem (hA hx)]
  exact hfG x hx

end aux_sym_5167.aux_sym_7962.aux_sym_279
