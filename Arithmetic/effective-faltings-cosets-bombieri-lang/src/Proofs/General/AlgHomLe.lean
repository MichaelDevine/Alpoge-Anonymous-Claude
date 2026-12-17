module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open Pointwise

theorem aux_le_lem_10583 (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.AuxStruct13 K} {H : AddSubgroup (S.G.AuxStruct13 S.E)} (hH : H ≤ S.aux_sym_9847 P)
    (aux_sym_2075 : AuxNs53 H) {R : ℕ} (hR : R ≠ 0) : H ≤ S.aux_sym_9847 (R • P) := by
  obtain ⟨K₀, P₀, hgen, rfl⟩ := S.aux_lem_2460 P
  intro s hs
  obtain ⟨s', h_step_42163, rfl⟩ := aux_sym_2075 R hR s hs
  have h_step_34201 : s' ∈ S.aux_sym_9847 P₀ := by
    have h := hH h_step_42163
    rwa [AuxNs1802.aux_sym_9847, S.eq_of_alg_hom_lem_17] at h
  obtain ⟨τ, hτ⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S hgen
  have key : S.G.map S.homogeneous ((τ (.ofAdd ⟨s', h_step_34201⟩) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (R • P₀) =
      R • P₀ + S.const K₀ (R • s') := by
    rw [map_nsmul, hτ, nsmul_add, map_nsmul]
  rw [AuxNs1802.aux_sym_9847, AddAction.mem_stabilizer_iff, ← map_nsmul, S.eq_of_alg_hom_lem_17,
    ← AuxNs1802.IntermediateFieldNumberFieldNs34.aux_eq_lem_2865, ← key, S.eq_of_alg_hom_lem_17]

end AuxNs3019.AuxNs3294.AuxNs5236
