import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_5628 : auxDef_9627 := by
  intro h L Ω F _ _ _ _ S S' M M' e E new hE R
  refine ⟨fun i => by rw [(h L S').1, (h L S).1, e.aux_sym_2928, R.val], ?_, fun β hβ => ⟨?_, ?_⟩⟩
  · have h1 : (Finset.univ : Finset S'.ι) = Finset.univ.map e.ι ∪ E.image new := by
      ext i'
      simpa using R.all i'
    have h2 : Disjoint (Finset.univ.map e.ι) (E.image new) := by
      rw [Finset.disjoint_left]
      intro i' h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨β, hβ, h3⟩ := Finset.mem_image.mp h2
      exact (R.aux_sym_2695 β hβ).1 i h3.symm
    change Finset.univ.card = Finset.univ.card + _
    rw [h1, Finset.card_union_of_disjoint h2, Finset.card_map, Finset.card_image_of_injOn R.inj]
  · rw [(h L S').1, (R.aux_sym_2695 β hβ).2.1, (R.aux_sym_2695 β hβ).2.2]
    rfl
  · have n1 := (hE β hβ).1
    have ne : S'.aux_sym_2786 (e.up β) ≠ S'.aux_sym_2786 (e.up (S.aux_sym_2786 β)) := fun h =>
      S.aux_iff_lem_1779.mp n1 (e.up.injective (S'.aux_sym_9172 h)).symm
    have h1 : ({S'.aux_sym_2786 (e.up β), S'.aux_sym_2786 (e.up (S.aux_sym_2786 β))} : Finset S'.aux_sym_10325) = S'.aux_decl_114.filter fun γ => γ.1 = new β := by
      refine Finset.eq_of_subset_of_card_le (fun γ hγ => ?_) ?_
      · rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Finset.mem_filter.mpr ⟨S'.aux_sym_1375.mpr ((R.nodes β).mpr n1), (R.cut β hβ).1⟩
        · rw [Finset.mem_singleton.mp hγ]
          exact Finset.mem_filter.mpr
            ⟨S'.aux_sym_1375.mpr ((R.nodes _).mpr (S.aux_sym_1375.mpr n1)), (R.cut β hβ).2⟩
      · rw [Finset.card_pair ne]
        exact (R.aux_sym_2695 β hβ).2.2.le
    intro γ hγ
    have := Finset.ext_iff.mp h1 γ
    simpa [hγ] using this.symm

end aux_sym_5167.AuxNs6291.AuxNs2339
