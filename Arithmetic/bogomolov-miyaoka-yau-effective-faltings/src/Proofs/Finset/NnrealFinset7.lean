import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_25400 : auxDef_2797 := by
  intro h_step_21720 hH h_step_2653 L Ω F _ _ _ _ _ _ t hB X b S M hM q
  let s := S.aux_decl_114.filter fun β => q (S.d β.1) ∧ q (S.d (S.aux_sym_2786 β).1)
  have aux_sym_4919 : ∀ β ∈ s, S.aux_sym_2786 β ∈ s := fun β hβ => Finset.mem_filter.mpr
    ⟨S.aux_sym_1375.mpr (Finset.mem_filter.mp hβ).1, by rw [S.aux_sym_5386]; exact (Finset.mem_filter.mp hβ).2.symm⟩
  obtain ⟨E, hs, e1, -⟩ := aux_decl_989 S.aux_sym_2786 s aux_sym_4919 (fun β _ => S.aux_sym_5386 β)
    (fun β h => S.aux_iff_lem_1779.mp (Finset.mem_filter.mp h).1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.finsetDef_220 E := fun β hβ => ⟨(Finset.mem_filter.mp (hs hβ)).1, (e1 β (hs hβ)).mp hβ⟩
  have hq : ∀ β ∈ S.aux_decl_114, β ∈ E ∨ S.aux_sym_2786 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.aux_sym_2786 β).1) := fun β hβ =>
    ⟨fun h => (Finset.mem_filter.mp (h.elim (fun h => hs h) fun h => S.aux_sym_5386 β ▸ aux_sym_4919 _ (hs h))).2,
      fun h => or_iff_not_imp_right.mpr (e1 β (Finset.mem_filter.mpr ⟨hβ, h⟩)).mpr⟩
  have H := hH L Ω F t hB X b S M hM
  choose! c c0 c1 using fun β hβ => (H β hβ).1
  obtain ⟨S', M', e, new, h', R, hm⟩ := h_step_21720 L Ω F t hB X b S M hM E c hE fun β hβ =>
    (H β (hE β hβ).1).2.1 _ (c0 β (hE β hβ).1) (c1 β (hE β hβ).1)
  have aux_sym_8482 : ∀ β ∈ E, M.auxDef_9103 b.1 β (M'.v (new β)) := fun β hβ =>
    ⟨c β, c0 β (hE β hβ).1, c1 β (hE β hβ).1, hm β hβ⟩
  refine ⟨E, S', M', e, new, hE, hq, h', R, fun j hj h i' => ?_⟩
  obtain ⟨π, ρ, h1, h2⟩ := h_step_2653 L Ω F t hB X b S M hM j hj h
  rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
  · exact ⟨e.ι (π i), fun f => by rw [e.v, e.v, (h1 i).2]⟩
  have n1 := (hE β hβ).1
  have aux_sym_6544 : ρ β ∈ S.aux_decl_114 := S.aux_iff_lem_1779.mpr fun h => S.aux_iff_lem_1779.mp n1 (ρ.injective ((h2 β).2.1.trans h))
  rcases (hq _ aux_sym_6544).mpr (by
    rw [← (h2 β).2.1, (h2 _).1, (h2 _).1, (h1 _).1, (h1 _).1]
    exact (hq β n1).mp (.inl hβ)) with h3 | h3
  · exact ⟨_, (h2 β).2.2 n1 _ _ (aux_sym_8482 β hβ) (aux_sym_8482 _ h3)⟩
  · exact ⟨_, (h2 β).2.2 n1 _ _ (aux_sym_8482 β hβ) (S.aux_sym_5386 (ρ β) ▸ (H _ (hE _ h3).1).2.2.2 _ (aux_sym_8482 _ h3))⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
