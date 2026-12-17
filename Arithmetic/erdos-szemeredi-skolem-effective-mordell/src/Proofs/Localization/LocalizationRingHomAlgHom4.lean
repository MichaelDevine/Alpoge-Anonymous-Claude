module
public import Proofs.Derivation.DerivationMvpolyMatrix54

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private theorem of_subalgebra_lem_37 (p : ℕ) [CharP K p] (C : Subalgebra R K) : CharP C p :=
  ⟨fun x ↦ by rw [← CharP.cast_eq_zero_iff K p x, ← Subtype.val_inj]; rfl⟩

private theorem localization_alg_hom_lem_8 (𝒟 : aux_sym_2482 g n n' ι B S R K) (c : ι) :
    IsLocalization ((IsUnit.submonoid S).comap (algebraMap (𝒟.aux_sym_4269 c) S)) S where
  map_units τ := τ.2
  surj z := by
    obtain ⟨τ, hτ, hu, hz⟩ := 𝒟.exists_unit c z
    exact ⟨(⟨τ * z, hz⟩, ⟨⟨τ, hτ⟩, hu⟩), mul_comm z τ⟩
  exists_of_eq h := ⟨1, by rw [Subtype.val_injective h]⟩

theorem aux_lem_8493 : auxDef_7218 := by
  intro aux_sym_5952 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ c
  let L := 𝒟.aux_sym_4269 c
  let C := 𝒟.aux_sym_7565 c
  have := of_subalgebra_lem_37 p C
  have := 𝒟.smooth c
  let π : L →+* C := (𝒟.red.comp L.val.toRingHom).codRestrict C fun v ↦ 𝒟.aux_sym_9511 c v v.2
  have hπ : π.comp (algebraMap B L) = (algebraMap R C).comp 𝒟.base :=
    RingHom.ext fun b ↦ Subtype.ext (𝒟.aux_sym_6228 b)
  obtain ⟨δ₁, hδ₁, e₁⟩ := aux_sym_5952 p B L C π (algebraMap R C ε) (fun b ↦ algebraMap R C (δ b))
    (hπ ▸ hδ.map (algebraMap R C))
  have := localization_alg_hom_lem_8 𝒟 c
  have := Algebra.FormallySmooth.of_isLocalization
    (Rₘ := S) ((IsUnit.submonoid S).comap (algebraMap L S))
  obtain ⟨δ', aux_sym_5513, e'⟩ := aux_sym_5952 p L S K 𝒟.red (algebraMap R K ε) (fun v ↦ δ₁ v) (hδ₁.map (algebraMap C K))
  refine ⟨δ', aux_sym_5513, fun b ↦ ?_, fun v aux_sym_6589 ↦ ?_⟩
  · exact (e' (algebraMap B L b)).trans (congrArg Subtype.val (e₁ b))
  · exact (e' ⟨v, aux_sym_6589⟩) ▸ (δ₁ ⟨v, aux_sym_6589⟩).2

end aux_sym_5167.aux_sym_6953.AuxNs60
