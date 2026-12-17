import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Matrix.MatrixDetComplexEq22

open Filter Topology
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_9732 : AuxStruct51 → auxDef_5440 → auxDef_10626 := by
  intro L cl n Z
  obtain ⟨h1, -, -, h3, -⟩ := cl n Z
  have h4 := fun (c c' : AuxStruct121 n Z.M) (a : complexDerivDef_28 c) (b : complexDerivDef_28 c') => h3 c c' (h1 c a).1 (h1 c' b).1
  have G := L.aux_sym_4746 n
  have aux_sym_10448 : ∀ c c' : AuxStruct121 n Z.M, complexDerivDef_28 c → complexDerivDef_28 c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℂ ∞ (c' ∘ c.symm) (c x) := fun c c' a b x hx => by
    have o := c.isOpen_inter_preimage_symm c'.open_source
    refine (L.aux_sym_2105 _ _ (c' ∘ c.symm) _ o fun y hy => ?_).contDiffAt (o.mem_nhds ⟨c.map_source hx.1, ?_⟩)
    · have := ((h4 c c' a b (c.symm y) ⟨c.map_target hy.1, hy.2⟩).2.2.2.2.2 a b).1
      rw [c.right_inv hy.1] at this
      exact this.differentiableWithinAt
    · rw [Set.mem_preimage, c.left_inv hx.1]
      exact hx.2
  have nb : ∀ c c' : AuxStruct121 n Z.M, ∀ x ∈ c.source ∩ c'.source, ∀ p : E n → Prop, (∀ᶠ y in 𝓝 (c x), p y) →
      ∀ᶠ y in 𝓝 (c' x), ∃ x' ∈ c.source ∩ c'.source, y = c' x' ∧ p (c x') := fun c c' x hx p h => by
    rw [← c'.map_nhds_eq hx.2, eventually_map]
    filter_upwards [(c.open_source.inter c'.open_source).mem_nhds hx, (c.continuousAt hx.1).eventually h] with x' u v using ⟨x', u, rfl, v⟩
  intro c c' x a b hx hx'
  have one : ∀ μ W, aux_sym_57 μ c W x → aux_sym_57 μ c' (fun y => aux_sym_79 c c' (c (c'.symm y)) (W (c (c'.symm y)))) x := fun μ W l => by
    refine ⟨b, hx', (nb c c' x ⟨hx, hx'⟩ _ l.2.2).mono ?_⟩
    rintro _ ⟨x', m, rfl, aux_sym_3055, aux_sym_2416⟩
    have k := h4 c c' a b x' m
    have k' := h4 c' c b a x' ⟨m.2, m.1⟩
    obtain ⟨s, T, h_step_48776, aux_sym_3391⟩ := AuxNs3873.aux_sym_158 (aux_sym_10448 c c' a b x' m) aux_sym_3055 k'.1 (congrArg c (c'.left_inv m.2))
    refine ⟨s, Eq.trans ?_ (congrArg aux_sym_19 aux_sym_3391).symm⟩
    have r : auxDef_3530 μ c' (c' x') = (aux_sym_79 c c' (c x') ∘L auxDef_3530 μ c (c x')) ∘L aux_sym_79 c' c (c' x') := by
      rw [auxDef_3530, auxDef_3530, c.left_inv m.1, c'.left_inv m.2, k.2.2.2.1, k'.2.2.1]
      rfl
    have aux_sym_966 := fun X => ((G.1 _ (k.2.2.2.2.2 a b).2).2.2.2.1 X).1
    have h_step_35810 := fun X => ((G.1 _ (k'.2.2.2.2.2 b a).2).2.2.2.1 X).2
    show _ = aux_sym_19 (((1 : ℂ) • T + aux_sym_79 c c' (c x') ∘L fderiv ℝ W (c x')) ∘L aux_sym_79 c' c (c' x'))
    rw [r, h_step_35810, h_step_35810, (G.2.2 1 T _).1, (G.1 T h_step_48776).2.2.2.2.1, smul_zero, zero_add, aux_sym_966, aux_sym_966, aux_sym_2416]
  refine ⟨one, fun μ w l => ?_, fun Ω t => ?_, ?_⟩
  · have e : auxDef_14233 w c' =ᶠ[𝓝 (c' x)] fun y => aux_sym_79 c c' (c (c'.symm y)) (auxDef_14233 w c (c (c'.symm y))) := by
      refine (nb c c' x ⟨hx, hx'⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show auxDef_14233 w c' (c' x') = aux_sym_79 c c' (c (c'.symm (c' x'))) (auxDef_14233 w c (c (c'.symm (c' x'))))
      rw [c'.left_inv m.2, auxDef_14233, auxDef_14233, c'.left_inv m.2, c.left_inv m.1, (h4 c c' a b x' m).2.2.2.1]
      rfl
    exact ⟨b, hx', ((one μ _ l).2.2.and e.eventuallyEq_nhds).mono fun y h => ⟨h.1.1.congr_of_eventuallyEq h.2, h.1.2.trans (congrArg aux_sym_19 h.2.fderiv_eq.symm)⟩⟩
  · obtain ⟨c₁, a₁, m₁, aux_sym_5811⟩ := t x
    have e : detComplexDef_3 Ω c =ᶠ[𝓝 (c x)] fun y => (aux_sym_211 (aux_sym_79 c c₁ y)).det * detComplexDef_3 Ω c₁ (c₁ (c.symm y)) := by
      refine (nb c₁ c x ⟨m₁, hx⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show detComplexDef_3 Ω c (c x') = (aux_sym_211 (aux_sym_79 c c₁ (c x'))).det * detComplexDef_3 Ω c₁ (c₁ (c.symm (c x')))
      rw [c.left_inv m.2, detComplexDef_3, detComplexDef_3, c.left_inv m.2, c₁.left_inv m.1, (h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.1,
        (G.1 _ ((h1 c₁ a₁).2 _ (c₁.map_source m.1)).1).2.2.1, Matrix.det_mul]
      ring
    refine ((nb c₁ c x ⟨m₁, hx⟩ _ aux_sym_5811).and e.eventuallyEq_nhds).mono ?_
    rintro _ ⟨⟨x', m, rfl, d⟩, e'⟩
    have d' : DifferentiableAt ℂ (detComplexDef_3 Ω c₁ ∘ c₁ ∘ c.symm) (c x') :=
      DifferentiableAt.comp (c x') (by rw [Function.comp_apply, c.left_inv m.2]; exact d) ((h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.2.2.2 a a₁).1
    exact ((AuxNs3873.aux_sym_1282 (aux_sym_10448 c c₁ a a₁ x' ⟨m.2, m.1⟩)).mul d').congr_of_eventuallyEq e'
  · rw [auxDef_9352, auxDef_9352, c.left_inv hx, c'.left_inv hx', (h4 c c' a b x ⟨hx, hx'⟩).2.2.1, ((G.1 _ ((h1 c' b).2 _ (c'.map_source hx')).1).2.2.2.2.2 _).1]

end aux_sym_7646.aux_sym_8701
