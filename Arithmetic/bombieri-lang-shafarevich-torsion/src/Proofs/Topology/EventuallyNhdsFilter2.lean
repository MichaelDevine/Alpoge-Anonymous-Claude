import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Topology.ComplexTendstoEventuallyEq

noncomputable section
open Filter Topology
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_22931 : AuxStruct12 → AuxNs6112 := by
  intro _ n a Z Γ Y π Ω v
  have ex : ∀ (c : AuxStruct121 n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ aux_sym_10408 π c' c := fun c y m => aux_sym_10278.aux_sym_8502 (v.aux_sym_7565 y) (mem_chart_source _ y) m
  have fb := fun x => aux_sym_10278.aux_sym_347 (π := π) (x := x) v.aux_sym_3187.1 (v.aux_sym_3187.2 x).1 (fun y e => (v.pow y).trans (congrArg Γ e)) (v.bij x)
  have ho : ∀ c' (c : AuxStruct121 n Z.M), aux_sym_10408 π c' c → complexDerivDef_28 c → complexDerivDef_28 c' := fun c' c h k y₀ y m => by
    obtain ⟨p, q⟩ := k (π y₀) (π y) ⟨(h y m.1).1, (v.aux_sym_7565 y₀ y m.2).1⟩
    rw [← (h y m.1).2] at p
    rw [← (v.aux_sym_7565 y₀ y m.2).2] at q
    exact ⟨p.congr_of_eventuallyEq (aux_sym_10278.aux_decl_441 h (v.aux_sym_7565 y₀) m.1 m.2), q.congr_of_eventuallyEq (aux_sym_10278.aux_decl_441 (v.aux_sym_7565 y₀) h m.2 m.1)⟩
  have tg : ∀ c' (c : AuxStruct121 n Z.M), aux_sym_10408 π c' c → ∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ auxDef_3953 c' z = auxDef_3953 c z := fun c' c h z m => by
    obtain ⟨p, q⟩ := aux_sym_10278.aux_decl_344 h m
    have a1 := (aux_sym_10278.aux_decl_441 h (v.aux_sym_7565 _) (c'.map_target m) (mem_chart_source _ _)).fderiv_eq (𝕜 := ℝ)
    have a2 := (aux_sym_10278.aux_decl_441 (v.aux_sym_7565 _) h (mem_chart_source _ _) (c'.map_target m)).fderiv_eq (𝕜 := ℝ)
    rw [c'.right_inv m] at a1
    refine ⟨p, q, ?_, ?_⟩
    · rw [toP, toP, ← q]
      exact a1
    · rw [auxDef_3953, auxDef_3953, ← q, ← (v.aux_sym_7565 _ _ (mem_chart_source _ (c'.symm z))).2]
      exact a2
  have nb : ∀ (c' : AuxStruct121 n Y.M), ∀ y ∈ c'.source, ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target := fun c' y m => c'.open_target.mem_nhds (c'.map_source m)
  have li : ∀ c' (c : AuxStruct121 n Z.M), aux_sym_10408 π c' c → ∀ μ W W', ∀ y ∈ c'.source, W' =ᶠ[𝓝 (c' y)] W → aux_sym_57 μ c W (π y) → aux_sym_57 (μ ∘ π) c' W' y := fun c' c h μ W W' y m e k => by
    refine ⟨ho c' c h k.1, m, ?_⟩
    have w := k.2.2
    rw [← (h y m).2] at w
    filter_upwards [w, nb c' y m, e.eventuallyEq_nhds] with z p q r
    obtain ⟨-, t1, t2, aux_sym_9222⟩ := tg c' c h z q
    refine ⟨p.1.congr_of_eventuallyEq r, ?_⟩
    rw [r.fderiv_eq, ← p.2, auxDef_3530, auxDef_3530, t2, aux_sym_9222, Function.comp_apply, t1]
  refine ⟨continuous_iff_continuousAt.2 fun y => aux_sym_10278.aux_decl_22 (v.aux_sym_7565 y) (mem_chart_source _ y), fun x => (fb x).elim fun f p => ⟨f ⟨0, v.aux_sym_3187.1⟩, p.1 (Set.mem_univ _)⟩, ex,
    fun c' c h => ⟨ho c' c h, tg c' c h, fun μ W y m => li c' c h μ W W y m EventuallyEq.rfl⟩, fun μ => ⟨fun k y => ?_, fun ⟨w, k⟩ => ⟨w ∘ π, fun y => ?_⟩, fun k y => ?_⟩,
    fun c x m => aux_sym_10278.aux_sym_4316 fb (ex c) m⟩
  · obtain ⟨c, W, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    exact ⟨c', W, li c' c h μ W W y m EventuallyEq.rfl p⟩
  · obtain ⟨c, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    refine ⟨c', li c' c h μ _ _ y m ((nb c' y m).mono fun z q => ?_) p⟩
    obtain ⟨-, t1, -, aux_sym_9222⟩ := tg c' c h z q
    rw [auxDef_14233, auxDef_14233, aux_sym_9222, Function.comp_apply, t1]
  · obtain ⟨c, W, θ, φ, p, q, r⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    have e : ∀ᶠ z in 𝓝 (c' y), auxDef_9352 Y.g c' z = auxDef_9352 Z.g c z := (nb c' y m).mono fun z u => by
      obtain ⟨-, t1, t2, -⟩ := tg c' c h z u
      rw [auxDef_9352, auxDef_9352, t2, v.g, t1]
    rw [← (h y m).2] at q r
    refine ⟨c', W, θ, φ, li c' c h μ W W y m EventuallyEq.rfl p, (e.and q).mono fun z u => ?_, (e.and r).mono fun z u => ?_⟩
    · rw [u.1]
      exact u.2
    · rw [u.1]
      exact u.2

end aux_sym_7646.aux_sym_8701
