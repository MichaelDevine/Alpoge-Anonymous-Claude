import Proofs.IntermediateField.IntermediateFieldValuationSubmodule5

namespace aux_sym_5167.AuxNs727.AuxNs266

open Subgroup

theorem eq_of_subgroup_lem_34 {G : Type} [Group G] (H Y : Subgroup G) :
    H.relIndex Y = (MulAction.orbit Y ((1 : G) : G ⧸ H)).ncard := by
  rw [← MulAction.index_stabilizer]
  unfold relIndex
  congr 1
  ext y
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.smul_def]
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

theorem aux_lem_31331 : auxDef_5805 := by
  intro G Γ _ _ ρ H S h_step_8873 hS
  set N := ρ.ker
  set X : Subgroup G := (H.map ρ).comap ρ ⊓ S with h_step_47152
  have h_step_37984 : H ≤ X := fun h hh => ⟨⟨h, hh, rfl⟩, h_step_8873 hh⟩
  have h_step_20085 : X ≤ S := inf_le_right
  have t1 : H.relIndex X * X.relIndex S = H.relIndex S := relIndex_mul_relIndex H X S h_step_37984 h_step_20085
  have t2 : X.relIndex S = (H.map ρ).index := by
    rw [h_step_47152, inf_relIndex_right, relIndex_comap, hS, relIndex_top_right]
  have aux_sym_9222 : (H ⊓ N).relIndex (S ⊓ N) = H.relIndex (S ⊓ N) := by
    rw [← inf_relIndex_right (H ⊓ N) (S ⊓ N), ← inf_relIndex_right H (S ⊓ N)]
    congr 1
    ext g
    simp only [Subgroup.mem_inf]
    constructor
    · rintro ⟨⟨a, _⟩, b, c⟩; exact ⟨a, b, c⟩
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, c⟩, b, c⟩
  have ho : MulAction.orbit X ((1 : G) : G ⧸ H) = MulAction.orbit (S ⊓ N : Subgroup G) ((1 : G) : G ⧸ H) := by
    ext q
    simp only [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      rw [h_step_47152, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map] at hx
      obtain ⟨⟨h, hh, hxh⟩, hxS⟩ := hx
      refine ⟨⟨x * h⁻¹, Subgroup.mem_inf.2 ⟨S.mul_mem hxS (S.inv_mem (h_step_8873 hh)), ?_⟩⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hxh, mul_inv_cancel]
      · rw [Subgroup.mk_smul, Subgroup.mk_smul, MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one, QuotientGroup.eq]
        simpa [mul_assoc] using hh
    · rintro ⟨⟨n, hn⟩, rfl⟩
      rw [Subgroup.mem_inf, MonoidHom.mem_ker] at hn
      refine ⟨⟨n, ?_⟩, rfl⟩
      rw [h_step_47152, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map]
      exact ⟨⟨1, H.one_mem, by rw [map_one, hn.2]⟩, hn.1⟩
  have aux_sym_8421 : H.relIndex X = H.relIndex (S ⊓ N) := by
    rw [eq_of_subgroup_lem_34, eq_of_subgroup_lem_34, ho]
  rw [← t1, t2, aux_sym_9222, aux_sym_8421, mul_comm]

end aux_sym_5167.AuxNs727.AuxNs266
