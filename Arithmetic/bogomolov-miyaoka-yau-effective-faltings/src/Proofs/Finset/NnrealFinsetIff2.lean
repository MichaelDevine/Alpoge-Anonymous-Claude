import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_iff_lem_333 {L : Type} [Field L] (S : AuxNs5357 L) {β : S.aux_sym_10325} (hβ : β ∈ S.aux_decl_114) (h : S.val (S.aux_sym_2786 β).1 = 2) :
    S.aux_sym_3399 β ∈ S.aux_decl_114 ∧ S.aux_sym_3399 β ≠ β ∧ ∀ γ ∈ S.aux_decl_114, γ.1 = (S.aux_sym_2786 β).1 ↔ γ = S.aux_sym_2786 β ∨ γ = S.aux_sym_2786 (S.aux_sym_3399 β) := by
  have ex : ∃ β' ∈ S.aux_decl_114, β' ≠ β ∧ (S.aux_sym_2786 β').1 = (S.aux_sym_2786 β).1 := by
    obtain ⟨γ, h1, h2⟩ := Finset.exists_mem_ne (show 1 < S.val (S.aux_sym_2786 β).1 by omega) (S.aux_sym_2786 β)
    exact ⟨S.aux_sym_2786 γ, S.aux_sym_1375.mpr (Finset.mem_filter.mp h1).1, fun e => h2 (by rw [← e, S.aux_sym_5386]),
      by rw [S.aux_sym_5386]; exact (Finset.mem_filter.mp h1).2⟩
  obtain ⟨f1, f2, aux_sym_2616⟩ := ex.choose_spec
  rw [show ex.choose = S.aux_sym_3399 β from (dif_pos ex).symm] at f1 f2 aux_sym_2616
  have e : ({S.aux_sym_2786 β, S.aux_sym_2786 (S.aux_sym_3399 β)} : Finset S.aux_sym_10325) = S.aux_decl_114.filter fun γ => γ.1 = (S.aux_sym_2786 β).1 := by
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)) ?_
    · exact Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr hβ, rfl⟩
    · exact Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr f1, aux_sym_2616⟩
    · rw [Finset.card_pair fun e => f2 (S.aux_sym_9172 e).symm]
      exact h.le
  exact ⟨f1, f2, fun γ hγ => by simpa [hγ] using (Finset.ext_iff.mp e γ).symm⟩

theorem aux_lem_3462 : auxDef_4736 := by
  intro hC hA L _ S
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := hA L S
  refine ⟨a1, a2, a3, fun β hβ h => ?_, fun hS β hβ => ?_, aux_sym_6438, fun S' I => ?_⟩
  · obtain ⟨f1, f2, aux_sym_2616⟩ := aux_iff_lem_333 S hβ h
    have tt := (aux_sym_2616 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)
    exact ⟨f1, f2, (S.aux_sym_9172 ((((aux_iff_lem_333 S f1 (tt ▸ h)).2.2 _ (S.aux_sym_1375.mpr hβ)).mp
      tt.symm).resolve_left fun e => f2 (S.aux_sym_9172 e).symm)).symm, aux_sym_2616⟩
  · have aux_sym_6544 := S.aux_sym_1375.mpr hβ
    have h1 := hS.2 β hβ
    have h2 := (hS.1 β.1).1
    simp only [AuxNs5357.aux_sym_1207, Finset.mem_filter, hβ, aux_sym_6544, true_and]
    refine ⟨by omega, fun h => ?_⟩
    have d0 : S.d (S.aux_sym_2786 β).1 = 0 := by
      have := (hS.1 (S.aux_sym_2786 β).1).1
      omega
    have v2 : S.val (S.aux_sym_2786 β).1 = 2 := by
      have := a1 (S.aux_sym_2786 β).1
      rw [d0, (hS.1 _).2 d0] at this
      omega
    obtain ⟨f1, -, aux_sym_2616⟩ := aux_iff_lem_333 S hβ v2
    have aux_sym_1186 := S.aux_sym_1375.mpr f1
    exact ⟨v2, f1, S.aux_sym_5386 (S.aux_sym_3399 β) ▸ (hS.2 _ aux_sym_1186).mp ((aux_sym_2616 _ aux_sym_1186).mpr (.inr rfl) ▸ d0)⟩
  have bij : Function.Bijective I.aux_sym_1028 :=
    have tb := fun i => aux_sym_9762.aux_bijective_lem_27 ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩
    ⟨I.π.injective.sigma_map (β₂ := fun i => aux_sym_9762 L (S'.K i)) fun i => (tb i).1,
      I.π.surjective.sigma_map (β₂ := fun i => aux_sym_9762 L (S'.K i)) fun i => (tb i).2⟩
  refine ⟨bij, fun h => ?_⟩
  have nd : ∀ β, I.aux_sym_1028 β ∈ S'.aux_decl_114 ↔ β ∈ S.aux_decl_114 := fun β => by
    rw [S.aux_iff_lem_1779, S'.aux_iff_lem_1779, ← h, bij.1.ne_iff]
  refine ⟨nd, fun i => ?_⟩
  have g := (hC.fld_1310 _ _ _ ⟨(I.φ i).toRingEquiv, .refl L, (I.φ i).commutes⟩).2
  have v : S'.val (I.π i) = S.val i := (Finset.card_bijective _ bij fun β => by
    rw [Finset.mem_filter, Finset.mem_filter, nd]
    exact and_congr_right' I.π.injective.eq_iff.symm).symm
  exact ⟨by rw [(hA L S').1, a1, g, v], v, g⟩

end aux_sym_5167.AuxNs6291.aux_sym_141
