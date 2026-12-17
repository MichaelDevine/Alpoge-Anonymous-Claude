import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq37
import Proofs.Galois.GaloisNumberFieldPlaceEq30
import Proofs.Galois.GaloisNumberFieldPlace35

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

theorem ideal_subgroup_eq_of_galois_lem (h₁ : galoisNumberFieldFinrankDef_13) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hc : IsCyclic Gal(L/K)) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) :
    Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ idealDef_114 K L p ∧
      IsCoprime p m ∧ aux_decl_111 K L p = g} = ⊤ := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  set G' := Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ idealDef_114 K L p ∧
      IsCoprime p m ∧ aux_decl_111 K L p = g} with hG'
  by_contra aux_sym_8036
  have hnorm : G'.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  set F := IntermediateField.fixedField G' with hF
  have hcF : IsCyclic Gal(F/K) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L)
  have h_step_8270 : 1 < Module.finrank K F := by
    have hpos : 0 < Module.finrank K F := Module.finrank_pos
    have hne1 : Module.finrank K F ≠ 1 := by
      intro h1
      rw [IntermediateField.finrank_eq_one_iff] at h1
      apply aux_sym_8036
      rw [← IntermediateField.fixingSubgroup_fixedField G', ← hF, h1,
        IntermediateField.fixingSubgroup_bot]
    omega
  obtain ⟨h_step_16645, h_step_50596, h_step_37543, -⟩ := h₁ K L hc
  obtain ⟨h_step_7741, h_step_53586, h_step_48379, h_step_29279⟩ := h₁ K F hcF
  set m' := h_step_7741 * h_step_16645 * m with hm'
  have h_step_12747 : m' ≠ ⊥ := by
    simp only [hm', ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨⟨h_step_53586, h_step_50596⟩, hm⟩
  have h_step_33290 : m' ≤ h_step_7741 := le_trans Ideal.mul_le_left Ideal.mul_le_left
  have hfin := h_step_29279 m' h_step_12747 h_step_33290
  have h_step_5493 : ∀ a b : Gal(F/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(F/K))
    exact fun a b => mul_comm a b
  have h_step_22516 : idealCardDef_2 K F m' ≤ 1 := by
    apply le_of_galois_number_field_lem_2
    intro p hp aux_sym_6094
    have h_step_12168 := aux_sym_6094
    rw [hm', IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h_step_12168
    obtain ⟨⟨h_step_38071, hpL⟩, h_step_7638⟩ := h_step_12168
    have key : ∀ I : Ideal (𝓞 K), IsCoprime p I → ¬ I ≤ p := by
      intro I h hI
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hI] at h
      exact hp.ne_top h
    have h_step_6906 : ¬ idealDef_114 K L p := fun h => key _ hpL ((h_step_37543 p hp).mpr h)
    have h_step_30362 : ¬ idealDef_114 K F p := fun h => key _ h_step_38071 ((h_step_48379 p hp).mpr h)
    have hmem : aux_decl_111 K L p ∈ G' := Subgroup.subset_closure ⟨p, hp, h_step_6906, h_step_7638, rfl⟩
    obtain ⟨Q, h_step_39640, h_step_37⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQp : Q.under (𝓞 K) = p := h_step_37.over.symm
    have hσ := of_galois_number_field_lem hab hp h_step_6906 Q hQp
    have hres := of_galois_number_field_lem_24 (F := F) Q _ hσ
    have h1 : (aux_decl_111 K L p).restrictNormal F = 1 := by
      ext x
      rw [AlgEquiv.one_apply]
      have hc1 := AlgEquiv.restrictNormal_commutes (aux_decl_111 K L p) F x
      change (((aux_decl_111 K L p).restrictNormal F x : F) : L) = (x : L)
      change algebraMap F L ((aux_decl_111 K L p).restrictNormal F x) = _
      rw [hc1]
      exact (IntermediateField.mem_fixedField_iff G' _).mp x.2 _ hmem
    rw [h1] at hres
    have : (Q.under (𝓞 F)).IsMaximal := by infer_instance
    have hQF : (Q.under (𝓞 F)).under (𝓞 K) = p := by rw [Ideal.under_under, hQp]
    have h_step_20863 : aux_decl_111 K F p = 1 := by
      have h2 := eq_of_galois_number_field_lem h_step_5493 (Q.under (𝓞 F))
        (eq_of_galois_number_field_lem_9 h_step_30362 _ hQF) 1 hres
      rwa [hQF] at h2
    obtain ⟨P, h_step_2512, hPp, h_step_43576⟩ := ideal_eq_of_galois_number_field_lem_7 h_step_5493 hp h_step_30362 h_step_20863
    refine ⟨P, Ring.ne_bot_of_isMaximal_of_not_isField h_step_2512 (RingOfIntegers.not_isField F), ?_, h_step_43576⟩
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hc'
    have hle : m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P :=
      calc m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P ⊔ m'.map (algebraMap (𝓞 K) (𝓞 F)) := le_sup_right
        _ = P := (h_step_2512.eq_of_le hc' le_sup_left).symm
    rw [Ideal.map_le_iff_le_comap] at hle
    apply key m' aux_sym_6094
    rw [← hPp]
    exact hle
  omega

end

end AuxNs3766

end AuxNs288
