import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

variable {X : Type} {n : ℕ}

private theorem compact_norm_abs_eq_zero_lem_2 [TopologicalSpace X] {U : MatrixLinearNs626 X n} {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) : U.ComplexAnalyticNs154 (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp [Function.comp, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private theorem compact_norm_abs_eq_zero_lem (Ω : Set X) (w : X → ℝ) :
    IsCompact {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} := by
  have hpi : {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} =
      Set.pi univ fun x => {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} := by
    ext f; simp
  rw [hpi]
  refine isCompact_univ_pi fun x => ?_
  by_cases hx : x ∈ Ω
  · have h_closed_hyp_32 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {z : ℂ | ‖z‖ ^ 2 ≤ w x} := by
      ext z; simp [hx]
    rw [h_closed_hyp_32]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √(w x))).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← abs_norm]
    exact Real.abs_le_sqrt hz
  · have h_closed_hyp_32 : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {0} := by
      ext z; simp [hx]
    rw [h_closed_hyp_32]
    exact isCompact_singleton

theorem tensor_liouville_eq_lem_360 : IsConvexMeasureEqPred8 := by
  classical
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 n X _ U φ G A C hU hφ hG hA h_step_hyp_13806 x₀ hx₀
  obtain ⟨h_mem_hyp_560, h_step_hyp_14752⟩ := hx₀
  set W := Submodule.span ℂ (U.core_arithmetic_eq_lem_244 φ)
  have h_abs_le_hyp_36 : (W : Set (X → ℂ)) = U.core_arithmetic_eq_lem_244 φ := (witt_subspace_eq_of_mvpoly_poly_lem_350.mass n X U hU).2.2.1 φ
  have : FiniteDimensional ℂ W := ((witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_2340 n X U hU).2 φ hφ).2.1
  have hcont : ∀ f, U.ComplexAnalyticNs154 f → ContinuousOn f U.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU).2.2.2.2.2.1
  choose! f hfhol h_step_hyp_38340 hfG using h_step_hyp_13806
  set F : X → X → ℂ := fun x => U.Ω.indicator (f x)
  have h_le_hyp_1532 : ∀ x ∈ A, F x ∈ W := fun x hx => Submodule.subset_span
    ⟨compact_norm_abs_eq_zero_lem_2 (hfhol x hx), fun y hy => Set.indicator_of_notMem hy _,
      C, fun y hy => by simp only [F, Set.indicator_of_mem hy]; exact h_step_hyp_38340 x hx y hy⟩
  have : (𝓝[A] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h_step_hyp_14752
  set u := Ultrafilter.of (𝓝[A] x₀)
  have hu : (u : Filter X) ≤ 𝓝[A] x₀ := Ultrafilter.of_le _
  have h_abs_le_hyp_170 : ∀ᶠ x in (u : Filter X), x ∈ A := hu self_mem_nhdsWithin
  have h_step_hyp_61118 : (u : Filter X) ≤ 𝓝[U.Ω] x₀ := hu.trans (nhdsWithin_mono _ hA)
  obtain ⟨g, h_step_hyp_21130, hg⟩ := (compact_norm_abs_eq_zero_lem U.Ω fun y => C * Real.exp (φ y)).ultrafilter_le_nhds
    (u.map F) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact h_abs_le_hyp_170.mono fun x hx y => ⟨fun hy => by simp only [F, Set.indicator_of_mem hy]; exact h_step_hyp_38340 x hx y hy,
        fun hy => Set.indicator_of_notMem hy _⟩)
  have hFg : Tendsto F u (𝓝 g) := by rwa [Ultrafilter.coe_map] at hg
  have h_mem_hyp_906 : g ∈ W := (Submodule.closed_of_finiteDimensional W).mem_of_tendsto hFg (h_abs_le_hyp_170.mono h_le_hyp_1532)
  set F' : X → W := fun x => if hx : x ∈ A then ⟨F x, h_le_hyp_1532 x hx⟩ else 0
  have hF' : Tendsto F' u (𝓝 ⟨g, h_mem_hyp_906⟩) := by
    refine tendsto_subtype_rng.2 (hFg.congr' (h_abs_le_hyp_170.mono fun x hx => ?_))
    simp [F', hx]
  set b := Module.finBasis ℂ W
  have matrix_linear_eq_lem_5150 : ∀ (h : W) (y : X), (h : X → ℂ) y = ∑ i, b.equivFun h i * (b i : X → ℂ) y := by
    intro h y
    have hsum := congrArg (fun k : W => (k : X → ℂ) y) (b.sum_equivFun h)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    exact hsum.symm
  have hc : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
  have hdiag : Tendsto (fun x => ((F' x : W) : X → ℂ) x) u (𝓝 (g x₀)) := by
    have hsum : Tendsto (fun x => ∑ i, b.equivFun (F' x) i * (b i : X → ℂ) x) u
        (𝓝 (∑ i, b.equivFun ⟨g, h_mem_hyp_906⟩ i * (b i : X → ℂ) x₀)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ ?_
      · exact ((continuous_apply i).comp hc).continuousAt.tendsto.comp hF'
      · have matrix_linear_eq_lem_7622 : (b i : X → ℂ) ∈ U.core_arithmetic_eq_lem_244 φ := h_abs_le_hyp_36 ▸ (b i).2
        exact ((hcont _ matrix_linear_eq_lem_7622.1) x₀ h_mem_hyp_560).tendsto.mono_left h_step_hyp_61118
    rw [show g x₀ = _ from matrix_linear_eq_lem_5150 ⟨g, h_mem_hyp_906⟩ x₀]
    exact hsum.congr fun x => (matrix_linear_eq_lem_5150 _ _).symm
  refine ⟨g, (show g ∈ U.core_arithmetic_eq_lem_244 φ from h_abs_le_hyp_36 ▸ h_mem_hyp_906).1, fun x hx => (h_step_hyp_21130 x).1 hx, ?_⟩
  have h_le_hyp_1668 : Tendsto G u (𝓝 (G x₀)) := (hG x₀ h_mem_hyp_560).tendsto.mono_left h_step_hyp_61118
  have hsq : Tendsto (fun x => ‖((F' x : W) : X → ℂ) x‖ ^ 2) u (𝓝 (‖g x₀‖ ^ 2)) := hdiag.norm.pow 2
  refine le_of_tendsto_of_tendsto h_le_hyp_1668 hsq (h_abs_le_hyp_170.mono fun x hx => ?_)
  simp only [F', dite_eq_left, hx, F, Set.indicator_of_mem (hA hx)]
  exact hfG x hx

end Arithmetic2.MilnorWood.MatrixLinearNs110
