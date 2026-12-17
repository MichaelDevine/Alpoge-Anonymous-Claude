module
public import Proofs.Scheme.SchemeSheafIdeal6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778

open CategoryTheory AlgebraicGeometry

public theorem aux_lem_8428 : auxDef_2436 := by
  intro L R _ _ _ _ _ A 𝒩 z h
  haveI := aux_lem_14357 𝒩
  haveI := aux_lem_16593 𝒩 (IsFractionRing.injective R L)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  haveI : Nonempty (𝒩.aux_sym_7162 ⁻¹ᵁ U) := ⟨⟨_, h.mem_open U.isOpen hz⟩⟩
  rw [aux_lem_17270] at ht
  have h1 : 𝒩.aux_sym_7162.app U s = 0 := by
    apply A.toOver.left.germToFunctionField_injective (𝒩.aux_sym_7162 ⁻¹ᵁ U)
    rw [map_zero]
    exact ht
  rw [Scheme.Hom.app_injective 𝒩.aux_sym_7162 U (h1.trans (map_zero _).symm), map_zero]

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778
