import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

private theorem aux_eq_lem_12392 {K : Type} [Field K] {R S : ValuationSubring K}
    (hR : IsDiscreteValuationRing R) (hS : S ≠ ⊤) (h : R ≤ S) : R = S := by
  have hbot : ∀ (I : Ideal R) [I.IsPrime], I = ⊥ → R.ofPrime I = ⊤ := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_bot R
  have hmax : ∀ (I : Ideal R) [I.IsPrime], I = IsLocalRing.maximalIdeal R → R.ofPrime I = R := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_top R
  have aux_sym_8036 : R.idealOfLE S h ≠ ⊥ := by
    intro h0
    apply hS
    rw [← ValuationSubring.ofPrime_idealOfLE R S h]
    exact hbot _ h0
  have hm : (R.idealOfLE S h).IsMaximal := IsPrime.to_maximal_ideal aux_sym_8036
  rw [← ValuationSubring.ofPrime_idealOfLE R S h]
  exact (hmax _ (IsLocalRing.eq_maximalIdeal hm)).symm

theorem aux_lem_16135 : auxDef_9815 := by
  intro hD hM hR k F _ _ _ _ P Q hPQ
  have hle : ¬ Q.R ≤ P.R := fun h =>
    hPQ (aux_sym_9762.aux_eq_lem_15170 (aux_eq_lem_12392 (hD k F Q) P.ne_top h).symm)
  obtain ⟨b, h_step_53993, h_step_29513⟩ := SetLike.not_le_iff_exists.mp hle
  have aux_sym_989 : b ≠ 0 := fun h => h_step_29513 (h ▸ P.R.zero_mem)
  have hPb : P.aux_sym_61 b < 0 := by
    have h1 : ¬ P.aux_decl_218 0 b := fun h => h_step_29513 ((hR k F P b).mpr h)
    unfold aux_sym_9762.aux_decl_218 at h1
    push Not at h1
    exact h1.2
  have hQb : 0 ≤ Q.aux_sym_61 b := ((hR k F Q b).mp h_step_53993).resolve_left aux_sym_989
  refine ⟨b⁻¹, inv_ne_zero aux_sym_989, ?_, ?_⟩
  · rw [P.aux_eq_lem_15486 hM aux_sym_989]
    omega
  · rw [Q.aux_eq_lem_15486 hM aux_sym_989]
    omega

end aux_sym_5167.AuxNs6291
