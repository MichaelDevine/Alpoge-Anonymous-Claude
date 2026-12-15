module
public import Proofs.WittSubspace.MatrixLinearNs12MvpolyPolySupp

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

namespace CoreArithmeticNs2146

variable {G : Type} [Group G] {H : Subgroup G} {B : Type} [CommRing B] [MulSemiringAction G B]

theorem core_arithmetic_eq_lem_19702 (hH : ∀ h ∈ H, ∀ b : B, h • b = b) {g₁ g₂ : G} (h : g₁⁻¹ * g₂ ∈ H) (b : B) :
    g₂ • b = g₁ • b := by
  rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group, mul_smul, hH _ h]

theorem core_arithmetic_prop_of_prod_lem_4 [Fintype (G ⧸ H)] (hH : ∀ h ∈ H, ∀ b : B, h • b = b) (g : G) (b : B) :
    g • ∏ q : G ⧸ H, q.out • b = ∏ q : G ⧸ H, q.out • b := by
  rw [Finset.smul_prod']
  calc ∏ q : G ⧸ H, g • q.out • b = ∏ q : G ⧸ H, (g • q).out • b := by
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [← mul_smul]
        refine (core_arithmetic_eq_lem_19702 hH (QuotientGroup.eq.mp ?_) b).symm
        rw [QuotientGroup.out_eq']
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        rfl
    _ = ∏ q : G ⧸ H, q.out • b := Equiv.prod_comp (MulAction.toPerm g : G ⧸ H ≃ G ⧸ H) (fun q : G ⧸ H => q.out • b)

theorem core_arithmetic_eq_lem_13760 (hH : ∀ h ∈ H, ∀ b : B, h • b = b) (b : B) :
    (QuotientGroup.mk 1 : G ⧸ H).out • b = b := by
  rw [core_arithmetic_eq_lem_19702 hH (QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm) b, one_smul]

end CoreArithmeticNs2146

open CoreArithmeticNs2146 in
theorem core_arithmetic_eq_lem_14278 : CoreArithmeticNs2146 := by
  intro G _ H B _ _ _ _ φ ψ hfin hH hinv
  classical
  have := Fintype.ofFinite (G ⧸ H)
  let I : G ⧸ H → Ideal B := fun q => RingHom.ker ((φ : B →+* ℂ).comp (MulSemiringAction.toRingHom G B q.out))
  have h_step_hyp_44910 : ∀ q b, b ∈ I q ↔ φ (q.out • b) = 0 := fun q b => by
    simp [I, RingHom.mem_ker]
  have hcover : (RingHom.ker (ψ : B →+* ℂ) : Set B) ⊆
      ⋃ q ∈ ((Finset.univ : Finset (G ⧸ H)) : Set (G ⧸ H)), (I q : Set B) := by
    intro b hb
    have hb' : ψ b = 0 := by simpa [RingHom.mem_ker] using hb
    have hψ : ψ (∏ q : G ⧸ H, q.out • b) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk 1)) (by rw [core_arithmetic_eq_lem_13760 hH, hb'])
    have hφ : ∏ q : G ⧸ H, φ (q.out • b) = 0 := by
      rw [← map_prod, hinv _ (fun g => core_arithmetic_prop_of_prod_lem_4 hH g b), hψ]
    obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.mp hφ
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe]
    exact ⟨q, (h_step_hyp_44910 q b).mpr hq⟩
  obtain ⟨q, -, hle⟩ := (Ideal.subset_union_prime (QuotientGroup.mk 1) (QuotientGroup.mk 1)
    (fun q _ _ _ => RingHom.ker_isPrime _)).mp hcover
  refine ⟨q.out, fun b => ?_⟩
  have hk : b - algebraMap ℂ B (ψ b) ∈ RingHom.ker (ψ : B →+* ℂ) := by
    simp [RingHom.mem_ker]
  have h0 := (h_step_hyp_44910 q _).mp (hle hk)
  rwa [smul_sub, _root_.smul_algebraMap, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at h0

end Arithmetic2.Variants.MatrixLinearNs12
