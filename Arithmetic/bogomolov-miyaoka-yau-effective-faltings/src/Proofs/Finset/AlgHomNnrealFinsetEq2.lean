import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem approx (hC : AuxNs2638) {L : Type} [Field L] (S : AuxNs5357 L) (Z : Finset S.aux_sym_10325) (h : ∀ β : S.aux_sym_10325, S.K β.1)
    (n : S.aux_sym_10325 → ℤ) : ∃ y : ∀ i, S.K i, ∀ β ∈ Z, β.2.aux_decl_218 (n β) (y β.1 - h β) := by
  choose y hy using fun i => hC.fld_520 L (S.K i) 
    (Z.preimage (fun P => (⟨i, P⟩ : S.aux_sym_10325)) fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    (fun P => h ⟨i, P⟩) fun P => n ⟨i, P⟩
  exact ⟨y, fun β hβ => hy β.1 β.2 (Finset.mem_preimage.mpr hβ)⟩

theorem eq_of_alg_hom_lem_257 (hC : AuxNs2638) {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (P : aux_sym_9762 k K)
    {a : K} {c : k} (h : P.aux_decl_218 1 (a - algebraMap k K c)) : P.aux_decl_218 0 a ∧ P.val a = c :=
  ⟨by simpa using hC.aux_sym_3120 _ _ P 0 _ _ (P.aux_lem_27824 zero_le_one h) (P.aux_sym_1816 hC.fld_124 c),
    P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h⟩

theorem aux_lem_24244 : AuxNs5005 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β γ Z h1 h2
  have hC := G.aux_sym_5632
  let c : S.aux_sym_10325 → L := fun δ => if δ = γ ∨ δ = S.aux_sym_2786 γ then 1 else 0
  obtain ⟨y, hy⟩ := approx hC S (S.aux_decl_114 ∪ (Z ∪ {β, γ})) (fun δ => algebraMap L _ (c δ)) fun _ => 1
  have hy' := fun δ h => eq_of_alg_hom_lem_257 hC _ (hy δ h)
  have aux_sym_2528 : ∀ δ, M.aux_sym_2528 (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
    rw [AuxStruct121.aux_sym_2528, inv_one, one_smul, hM.toAuxStruct159.aux_lem_22769]
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) ∅ (Z ∪ {β, γ}) y
    (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩) (fun _ _ h => h.elim) (fun _ h => h.elim)
    (fun δ hδ => by
      rw [aux_sym_2528, aux_sym_2528, mul_one, mul_one, (hy' δ (Finset.mem_union_left _ hδ)).2,
        (hy' _ (Finset.mem_union_left _ (S.aux_sym_1375.mpr hδ))).2]
      refine ⟨(hy' δ (Finset.mem_union_left _ hδ)).1, if_congr ?_ rfl rfl⟩
      rw [S.aux_sym_9172.eq_iff, S.aux_lem_12899.eq_iff, or_comm, @eq_comm _ δ (S.aux_sym_2786 γ)])
    fun δ _ h => (hy' δ (Finset.mem_union_right _ (h.resolve_left id))).1
  simp only [one_smul, mul_one] at a1 a2
  refine ⟨a, fun i => (a1 i).1, fun δ h => ⟨?_, (a1 _).1, (a1 _).1⟩, ?_, ?_⟩
  · by_cases hδ : δ ∈ S.aux_decl_114
    · exact a2 δ hδ
    · exact a3 δ hδ (.inr (by simpa [or_comm, or_assoc] using h.resolve_left hδ))
  · rw [(a1 _).2, (hy' β (by simp)).2]
    exact if_neg fun h => h.elim h1.symm fun h => h2 (by rw [h, S.aux_sym_5386])
  · rw [(a1 _).2, (hy' γ (by simp)).2]
    exact if_pos (.inl rfl)

end aux_sym_5167.AuxNs6291.AuxNs2339
