import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.LinearMap.LinearMapRingHomComplexEq

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_11900 : AuxStruct12 → AuxNs6112 → auxDef_457 := by
  intro _ hL n a Z Γ Y π Ω hc μ hT
  obtain ⟨w', f', hT⟩ := hT
  obtain ⟨-, -, -, hU, -, hS⟩ := hL n a Z Γ Y π Ω hc
  refine ⟨fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y, fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y, fun c x aux_sym_5811 hx => ?_⟩
  obtain ⟨c', up, ev⟩ := hS c x hx
  have t0 : ∀ i, c x ∈ (c' i).target := ev.self_of_nhds.1
  have U := fun i => (hU (c' i) c (up i)).2.1
  have H : ∀ i, (∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (auxDef_14233 w' (c' i)) z ∧
      aux_sym_19 (auxDef_3530 (μ ∘ π) (c' i) z) = aux_sym_19 (fderiv ℝ (auxDef_14233 w' (c' i)) z)) ∧ ContDiffAt ℝ ∞ (f' ∘ (c' i).symm) (c x) ∧
      ∀ k, aux_decl_11 k (f' ∘ (c' i).symm) (c x) = ∑ j, auxDef_14233 w' (c' i) (c x) j * auxDef_9352 Y.g (c' i) (c x) j k := by
    intro i
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hT (c' i) ((c' i).symm (c x)) ((hU (c' i) c (up i)).1 aux_sym_5811) ((c' i).map_target (t0 i))
    rw [(c' i).right_inv (t0 i)] at h1 h2
    exact ⟨h1, h2⟩
  have aux_sym_10544 : auxDef_14233 (fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y) c =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, auxDef_14233 w' (c' i) z := by
    filter_upwards [ev] with z hz
    have e : ∀ i, auxDef_14233 w' (c' i) z = auxDef_3953 c z (w' ((c' i).symm z)) := fun i => by
      rw [← (U i z (hz.1 i)).2.2.2]
      rfl
    change auxDef_3953 c z ((a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, w' y) = _
    rw [AuxNs5389.aux_sym_347 hz.2 w', map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i]
  have aux_sym_8653 : ((fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, (f' ∘ (c' i).symm) z := by
    filter_upwards [ev] with z hz
    change (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, f' y = _
    rw [AuxNs5389.aux_sym_347 hz.2 f']
    rfl
  have mF := AuxNs5389.aux_sym_181 _ aux_sym_8653 fun i => (H i).2.1
  refine ⟨⟨aux_sym_5811, hx, ?_⟩, mF.1, fun k => ?_⟩
  · filter_upwards [ev, aux_sym_10544.eventuallyEq_nhds, eventually_all.2 fun i => (H i).1] with z hz h1 h2
    have m := AuxNs5389.aux_sym_181 _ h1 fun i => (h2 i).1
    refine ⟨m.1, ?_⟩
    rw [m.2]
    refine AuxNs5389.sum_lem_240 hc.aux_sym_3187.1 (aux_sym_5531 n) _ _ fun i => ?_
    obtain ⟨-, u1, aux_sym_8753, aux_sym_10939⟩ := U i z (hz.1 i)
    have e : auxDef_3530 (μ ∘ π) (c' i) z = auxDef_3530 μ c z := by
      simp only [auxDef_3530, Function.comp_apply, u1, aux_sym_8753, aux_sym_10939]
    have h3 := (h2 i).2
    rw [e] at h3
    exact h3
  · rw [aux_decl_11, mF.2, aux_sym_10544.self_of_nhds]
    refine AuxNs5389.complex_sum_eq_lem_69 _ _ _ _ _ (fun j => auxDef_9352 Z.g c (c x) j k) fun i => ?_
    obtain ⟨-, u1, aux_sym_8753, -⟩ := U i _ (t0 i)
    have e : auxDef_9352 Y.g (c' i) (c x) = auxDef_9352 Z.g c (c x) := by
      rw [auxDef_9352, auxDef_9352, hc.g, u1, aux_sym_8753]
    have h3 := (H i).2.2 k
    rw [e] at h3
    exact h3

end aux_sym_7646.aux_sym_8701
