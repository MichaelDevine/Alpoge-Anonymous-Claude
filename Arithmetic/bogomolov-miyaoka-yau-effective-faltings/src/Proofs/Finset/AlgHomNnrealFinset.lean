import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_32777 : auxDef_11280 := by
  intro G K hT hP L Ω F _ _ _ _ _ _ t hB X b S M hM T hL
  let s := S.aux_decl_114.filter fun β => (S.aux_sym_2786 β).1 ∈ T ∧ S.val (S.aux_sym_2786 β).1 = 2
  have aux_sym_3399 : ∀ β ∈ s, S.aux_sym_3399 β ∈ s ∧ S.aux_sym_3399 β ≠ β ∧ S.aux_sym_3399 (S.aux_sym_3399 β) = β := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157⟩ := (K.skel L S).2.2.2.1 β h1 h2.2
    exact ⟨Finset.mem_filter.mpr ⟨f1, by rwa [(aux_sym_9157 _ (S.aux_sym_1375.mpr f1)).mpr (.inr rfl)]⟩, f2, aux_sym_2616⟩
  obtain ⟨r, hr, r1, -⟩ := aux_decl_989 S.aux_sym_3399 s (fun β h => (aux_sym_3399 β h).1) (fun β h => (aux_sym_3399 β h).2.2)
    (fun β h => (aux_sym_3399 β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have A : ∀ β ∈ s, ∃ (p p' : F) (c : Ω), M.AuxNs4866 β p ∧ M.AuxNs4866 (S.aux_sym_3399 β) p' ∧ c ≠ 0 ∧ aux_sym_6360 (b.1 c) = M.aux_decl_49 β ∧
      p * p' = algebraMap Ω F c := fun β hβ =>
    have h := Finset.mem_filter.mp hβ
    hP L Ω F t hB X b S M hM β h.1 h.2.2 (hL.small _ h.2.1).1 (hL.aux_sym_1207 β h.1 h.2.1 (aux_sym_3399 β hβ).2.1)
  have B : ∀ β ∈ S.aux_decl_114, (S.aux_sym_2786 β).1 ∈ T → ∃ p, M.AuxNs4866 β p := fun β hβ h =>
    (hT L Ω F t hB X b S M hM β hβ).1 (hL.small _ h).1
  choose! p p' c h1 h2 h3 h4 h5 using A
  choose! q hq using B
  have lt : ∀ β ∈ s, b.1 (c β) < 1 := fun β hβ => (iff_of_nnreal_lem_11 ((map_ne_zero _).mpr (h3 β hβ))).mp (by
    rw [h4 β hβ]
    exact add_pos ((K.coord L Ω F t hB X b S M hM β).2.2.2 (Finset.mem_filter.mp hβ).1).1
      ((K.coord L Ω F t hB X b S M hM _).2.2.2 (Finset.mem_filter.mp (aux_sym_3399 β hβ).1).1).1)
  refine ⟨fun β => if β ∈ r then p β else if β ∈ s then p' (S.aux_sym_3399 β) else q β, fun β hβ h_step_45884 => ?_⟩
  by_cases hs : β ∈ s
  · obtain ⟨f1, -, aux_sym_2616⟩ := aux_sym_3399 β hs
    by_cases h : β ∈ r
    · simp only [if_pos h, if_neg ((r1 β hs).mp h), if_pos f1, aux_sym_2616]
      exact ⟨h1 β hs, fun _ => ⟨c β, h3 β hs, lt β hs, h4 β hs, h5 β hs⟩⟩
    · simp only [if_neg h, if_pos hs, if_pos (not_not.mp ((r1 β hs).not.mp h))]
      refine ⟨by simpa only [aux_sym_2616] using h2 _ f1, fun _ => ⟨c _, h3 _ f1, lt _ f1, ?_, (mul_comm _ _).trans (h5 _ f1)⟩⟩
      rw [h4 _ f1, AuxStruct121.aux_decl_49, AuxStruct121.aux_decl_49, aux_sym_2616, add_comm]
  · simp only [if_neg hs, if_neg fun h => hs (hr h)]
    refine ⟨hq β hβ h_step_45884, fun hf => (hs (Finset.mem_filter.mpr ⟨hβ, h_step_45884, ((hL.small _ h_step_45884).2.resolve_left ?_)⟩)).elim⟩
    intro h1
    unfold AuxNs5357.aux_sym_3399 at hf
    split_ifs at hf with h
    · obtain ⟨γ, g1, g2, aux_sym_8244⟩ := h
      exact g2 (S.aux_sym_9172 (Finset.card_le_one.mp h1.le _ (Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr g1, aux_sym_8244⟩) _
        (Finset.mem_filter.mpr ⟨S.aux_sym_1375.mpr hβ, rfl⟩)))
    · exact hf rfl

end aux_sym_5167.AuxNs6291.AuxNs2339
