import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_25352 : auxDef_738 := by
  intro hC hK h_step_24630 hG L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have k := hK L Ω F b S V hb hV
  have ch := h_step_24630 L Ω F b S V hb hV f hn.full
  let e := Fintype.equivFin S.ι
  let B := S.aux_decl_114.filter fun β => e β.1 < e (S.aux_sym_2786 β).1
  have aux_sym_8287 : ∀ β, β ∈ B ↔ β ∈ S.aux_decl_114 ∧ e β.1 < e (S.aux_sym_2786 β).1 := fun β => Finset.mem_filter
  have aux_sym_9805 : ∀ β ∈ S.aux_decl_114, β ∉ B ↔ S.aux_sym_2786 β ∈ B := fun β hβ => by
    have := e.injective.ne (S.other β (S.aux_iff_lem_1779.1 hβ))
    rw [aux_sym_8287, aux_sym_8287, S.aux_sym_1375, S.aux_sym_5386]
    simp only [hβ, true_and]
    omega
  have card : S.aux_decl_114.card = 2 * B.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.aux_decl_114) fun β => e β.1 < e (S.aux_sym_2786 β).1
    have h2 : (S.aux_decl_114.filter fun β => ¬e β.1 < e (S.aux_sym_2786 β).1) = B.image S.aux_sym_2786 := by
      ext β
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨fun h => ⟨S.aux_sym_2786 β, (aux_sym_9805 β h.1).1 fun hh => h.2 ((aux_sym_8287 β).1 hh).2, S.aux_sym_5386 β⟩, ?_⟩
      rintro ⟨γ, hγ, rfl⟩
      have h3 := (aux_sym_8287 γ).1 hγ
      exact ⟨S.aux_sym_1375.2 h3.1, by rw [S.aux_sym_5386]; exact h3.2.not_gt⟩
    rw [h2, Finset.card_image_of_injective _ S.aux_sym_9172] at h1
    exact h1.symm.trans (two_mul _).symm
  obtain ⟨h1, h2⟩ := hG L Ω F b S V hb hV f B S.aux_sym_2786 hn.full fun β hβ =>
    ⟨hn.glue β ((aux_sym_8287 β).1 hβ).1, fun h => (aux_sym_9805 β ((aux_sym_8287 β).1 hβ).1).2 h hβ⟩
  have h3 := hn.count
  have aux_sym_1139 := fun q hq (h : ∀ β ∈ S.aux_decl_114, β.2.val (q β.1) = (S.aux_sym_2786 β).2.val (q (S.aux_sym_2786 β).1)) =>
    h2 (by omega) q hq fun β hβ => h β ((aux_sym_8287 β).1 hβ).1
  refine ⟨by omega, aux_sym_1139, fun β β' hβ => ⟨fun h => by_contra fun aux_sym_8036 => ?_, ?_⟩⟩
  · let χ : S.aux_sym_10325 → L := fun γ => if γ = β ∨ γ = S.aux_sym_2786 β then 1 else 0
    let T : Finset S.aux_sym_10325 := insert β (insert β' S.aux_decl_114)
    have h_step_16535 : ∀ γ ∈ T, V.aux_sym_8954 f γ := fun γ hγ => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact hβ
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      · exact h.2.1
      · exact (hn.glue γ hγ).1
    have : ∀ i, ∃ q : S.K i, (∀ P, V.aux_sym_8954 f ⟨i, P⟩ → P.aux_decl_218 0 q) ∧ ∀ P, ⟨i, P⟩ ∈ T → P.val q = χ ⟨i, P⟩ := fun i => by
      obtain ⟨Q, hQ⟩ := aux_lem_24872 hC ((k.aux_sym_3533 i f).1 (ch.aux_sym_3533 i)).2
      obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := hC.fld_2416 L (S.K i) (T.preimage (fun P => (⟨i, P⟩ : S.aux_sym_10325))
        (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i))).injOn) Q
        (fun P => algebraMap L _ (χ ⟨i, P⟩)) (fun _ => 1) fun hh => hQ (h_step_16535 ⟨i, Q⟩ (Finset.mem_preimage.1 hh))
      simp only [Finset.mem_preimage, aux_iff_lem_631 hC] at aux_sym_1323 aux_sym_1492
      refine ⟨q, fun P hP => ?_, fun P hP => (aux_sym_1323 P hP).2⟩
      by_cases hT : ⟨i, P⟩ ∈ T
      · exact (aux_sym_1323 P hT).1
      · exact aux_sym_1492 P hT (by rintro rfl; exact hQ hP)
    choose q aux_sym_1323 aux_sym_1492 using this
    obtain ⟨a, ha, hq⟩ := aux_sym_1139 q (fun γ hγ => aux_sym_1323 _ _ hγ) fun γ hγ => by
      rw [aux_sym_1492 _ _ (by simp [T, hγ]), aux_sym_1492 _ _ (by simp [T, S.aux_sym_1375.2 hγ])]
      refine if_congr (or_comm.trans (or_congr ?_ S.aux_sym_9172.eq_iff.symm)) rfl rfl
      exact ⟨fun h => by rw [show γ = _ from h]; exact S.aux_sym_5386 β, fun h => by rw [← h]; exact (S.aux_sym_5386 γ).symm⟩
    have h4 := h.2.2 a ha
    unfold AuxStruct285.ev at h4
    rw [hq, hq, aux_sym_1492 _ _ (by simp [T]), aux_sym_1492 _ _ (by simp [T])] at h4
    simp [χ, aux_sym_8036] at h4
  · rintro (rfl | rfl)
    · exact aux_lem_29850 V hβ
    · by_cases h : β ∈ S.aux_decl_114
      · exact hn.glue β h
      · rw [S.aux_iff_lem_272.1 h]; exact aux_lem_29850 V hβ

end aux_sym_5167.AuxNs6291.AuxNs6813
