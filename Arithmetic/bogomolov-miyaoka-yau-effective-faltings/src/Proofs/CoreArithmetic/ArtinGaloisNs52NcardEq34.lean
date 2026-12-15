import Proofs.MatrixLinear.ArtinGaloisNs52ConvexMeasureNs12

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open Subgroup

theorem ncard_eq_lem_34 {G : Type} [Group G] (H Y : Subgroup G) :
    H.relIndex Y = (MulAction.orbit Y ((1 : G) : G ⧸ H)).ncard := by
  rw [← MulAction.index_stabilizer]
  unfold relIndex
  congr 1
  ext y
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.smul_def]
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]

theorem core_arithmetic_eq_lem_24216 : IsMatrixLinearEqPred786 := by
  intro G Γ _ _ ρ H S h_step_hyp_10084 hS
  set N := ρ.ker
  set X : Subgroup G := (H.map ρ).comap ρ ⊓ S with h_step_hyp_53260
  have h_cont_hyp_184 : H ≤ X := fun h hh => ⟨⟨h, hh, rfl⟩, h_step_hyp_10084 hh⟩
  have h_mem_hyp_1612 : X ≤ S := inf_le_right
  have t1 : H.relIndex X * X.relIndex S = H.relIndex S := relIndex_mul_relIndex H X S h_cont_hyp_184 h_mem_hyp_1612
  have t2 : X.relIndex S = (H.map ρ).index := by
    rw [h_step_hyp_53260, inf_relIndex_right, relIndex_comap, hS, relIndex_top_right]
  have matrix_linear_le_lem_2088 : (H ⊓ N).relIndex (S ⊓ N) = H.relIndex (S ⊓ N) := by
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
      rw [h_step_hyp_53260, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map] at hx
      obtain ⟨⟨h, hh, hxh⟩, hxS⟩ := hx
      refine ⟨⟨x * h⁻¹, Subgroup.mem_inf.2 ⟨S.mul_mem hxS (S.inv_mem (h_step_hyp_10084 hh)), ?_⟩⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_inv, hxh, mul_inv_cancel]
      · rw [Subgroup.mk_smul, Subgroup.mk_smul, MulAction.Quotient.smul_coe, MulAction.Quotient.smul_coe,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one, QuotientGroup.eq]
        simpa [mul_assoc] using hh
    · rintro ⟨⟨n, hn⟩, rfl⟩
      rw [Subgroup.mem_inf, MonoidHom.mem_ker] at hn
      refine ⟨⟨n, ?_⟩, rfl⟩
      rw [h_step_hyp_53260, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_map]
      exact ⟨⟨1, H.one_mem, by rw [map_one, hn.2]⟩, hn.1⟩
  have matrix_linear_lt_lem_352 : H.relIndex X = H.relIndex (S ⊓ N) := by
    rw [ncard_eq_lem_34, ncard_eq_lem_34, ho]
  rw [← t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, mul_comm]

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
