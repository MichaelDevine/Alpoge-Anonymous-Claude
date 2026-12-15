import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.ArtinGalois.ArtinGaloisNs992Ring
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem ArtinGaloisNs1584 : ArtinGaloisStruct380 → WittSubspaceNs54 := by
  intro lift k Ω _ _ _ _ _ _ _ T hT
  have := IsAlgClosure.isAlgClosed (RatFunc k) (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k (RatFunc (algebraicClosure k Ω))).injective
  obtain ⟨T', f, h⟩ := ArtinGaloisNs992.polynomial_rings_eq_zero_of_inj_lem_4 (algebraicClosure k Ω) (fun h_step_hyp_54108 σ₀ i => by
    have : IsAlgClosure (RatFunc (algebraicClosure k Ω)) Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨O, σ, h⟩ := lift ℚ (RatFunc (algebraicClosure k Ω)) Ω h_step_hyp_54108 (.ofRingEquiv (f := σ₀) fun q => RingHom.map_rat_algebraMap σ₀.toRingHom q) i
    exact ⟨O, σ.toRingEquiv, h⟩) hT
  refine ⟨T', f, fun c => ⟨fun u O' m τ i => ?_, ArtinGaloisNs992.deg_ne_lem c⟩⟩
  obtain ⟨O, σ, a, b, e⟩ := h O' τ m i
  exact Subtype.ext ((e c).symm.trans (u O a σ b))
end SmoothHypersurfaces
