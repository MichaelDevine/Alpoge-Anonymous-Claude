import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.IntermediateField.IntermediateFieldPolyRingHomEq2
set_option autoImplicit false

namespace aux_sym_4033
theorem AuxNs3560 : algHomComapDef_10 → AuxNs340 := by
  intro lift k Ω _ _ _ _ _ _ _ T hT
  have := IsAlgClosure.isAlgClosed (RatFunc k) (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k (RatFunc (algebraicClosure k Ω))).injective
  obtain ⟨T', f, h⟩ := AuxNs2308.aux_sym_4978 (algebraicClosure k Ω) (fun h_step_47882 σ₀ i => by
    have : IsAlgClosure (RatFunc (algebraicClosure k Ω)) Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨O, σ, h⟩ := lift ℚ (RatFunc (algebraicClosure k Ω)) Ω h_step_47882 (.ofRingEquiv (f := σ₀) fun q => RingHom.map_rat_algebraMap σ₀.toRingHom q) i
    exact ⟨O, σ.toRingEquiv, h⟩) hT
  refine ⟨T', f, fun c => ⟨fun u O' m τ i => ?_, AuxNs2308.aux_sym_377 c⟩⟩
  obtain ⟨O, σ, a, b, e⟩ := h O' τ m i
  exact Subtype.ext ((e c).symm.trans (u O a σ b))
end aux_sym_4033
