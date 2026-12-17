module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule46

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

namespace AuxNs3677

variable {G : Type} [Group G] {H : Subgroup G} {B : Type} [CommRing B] [MulSemiringAction G B]

theorem aux_eq_lem_12697 (hH : ∀ h ∈ H, ∀ b : B, h • b = b) {g₁ g₂ : G} (h : g₁⁻¹ * g₂ ∈ H) (b : B) :
    g₂ • b = g₁ • b := by
  rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group, mul_smul, hH _ h]

theorem prod_eq_lem_41 [Fintype (G ⧸ H)] (hH : ∀ h ∈ H, ∀ b : B, h • b = b) (g : G) (b : B) :
    g • ∏ q : G ⧸ H, q.out • b = ∏ q : G ⧸ H, q.out • b := by
  rw [Finset.smul_prod']
  calc ∏ q : G ⧸ H, g • q.out • b = ∏ q : G ⧸ H, (g • q).out • b := by
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [← mul_smul]
        refine (aux_eq_lem_12697 hH (QuotientGroup.eq.mp ?_) b).symm
        rw [QuotientGroup.out_eq']
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        rfl
    _ = ∏ q : G ⧸ H, q.out • b := Equiv.prod_comp (MulAction.toPerm g : G ⧸ H ≃ G ⧸ H) (fun q : G ⧸ H => q.out • b)

theorem subgroup_eq_lem_2 (hH : ∀ h ∈ H, ∀ b : B, h • b = b) (b : B) :
    (QuotientGroup.mk 1 : G ⧸ H).out • b = b := by
  rw [aux_eq_lem_12697 hH (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm) b, one_smul]

end AuxNs3677

open AuxNs3677 in
theorem aux_lem_18505 : AuxNs3677 := by
  intro G _ H B _ _ _ _ φ ψ hfin hH hinv
  classical
  have := Fintype.ofFinite (G ⧸ H)
  let I : G ⧸ H → Ideal B := fun q => RingHom.ker ((φ : B →+* ℂ).comp (MulSemiringAction.toRingHom G B q.out))
  have h_step_39648 : ∀ q b, b ∈ I q ↔ φ (q.out • b) = 0 := fun q b => by
    simp [I, RingHom.mem_ker]
  have hcover : (RingHom.ker (ψ : B →+* ℂ) : Set B) ⊆
      ⋃ q ∈ ((Finset.univ : Finset (G ⧸ H)) : Set (G ⧸ H)), (I q : Set B) := by
    intro b hb
    have hb' : ψ b = 0 := by simpa [RingHom.mem_ker] using hb
    have hψ : ψ (∏ q : G ⧸ H, q.out • b) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk 1)) (by rw [subgroup_eq_lem_2 hH, hb'])
    have hφ : ∏ q : G ⧸ H, φ (q.out • b) = 0 := by
      rw [← map_prod, hinv _ (fun g => prod_eq_lem_41 hH g b), hψ]
    obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.mp hφ
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe]
    exact ⟨q, (h_step_39648 q b).mpr hq⟩
  obtain ⟨q, -, hle⟩ := (Ideal.subset_union_prime (QuotientGroup.mk 1) (QuotientGroup.mk 1)
    (fun q _ _ _ => RingHom.ker_isPrime _)).mp hcover
  refine ⟨q.out, fun b => ?_⟩
  have hk : b - algebraMap ℂ B (ψ b) ∈ RingHom.ker (ψ : B →+* ℂ) := by
    simp [RingHom.mem_ker]
  have h0 := (h_step_39648 q _).mp (hle hk)
  rwa [smul_sub, _root_.smul_algebraMap, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at h0

end aux_sym_5167.AuxNs105.aux_sym_66
