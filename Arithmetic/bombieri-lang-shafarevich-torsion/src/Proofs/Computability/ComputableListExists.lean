import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.Complex.RingHomComplexExists

namespace AuxNs4304

open SchemeGaloisNs

theorem aux_exists_lem_492 : ∃ _ : Primcodable aux_sym_4014, computableDef_38 :=
  have ⟨i, h, _⟩ := aux_sym_9224.ring_hom_complex_exists_lem_6
  ⟨i, h.add, h.mul⟩

theorem aux_lem_33292 [Primcodable aux_sym_4014] (field : computableDef_38) {β : ℕ → ℕ} (hβ : Computable β)
    (sound : auxDef_12125) (complete : numberFieldFinrankComputableDef_3 β) (search : computableListDef_15) : listDef_20 β := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := search field
  refine ⟨fun x => (List.range (β x.2 + 1)).flatMap fun g => R (x, g, H x.2), aux_sym_9224.aux_sym_7783.computable_of_list_lem
    (aux_sym_9224.aux_sym_7783.aux_lem_230 (aux_sym_9224.aux_sym_7783.add (hβ.comp .snd) (.const 1))) (h := fun (x : aux_sym_4014 × ℕ) g => R (x, g, H x.2))
    (hR.comp (Computable.fst.pair (Computable.snd.pair (hH.comp (Computable.snd.comp .fst))))),
    fun α n _ h₂ deg aux_sym_8326 => ⟨fun x hx => ?_, fun A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, aux_sym_7209⟩ := (search α n g (H n)).1 x hx
    obtain ⟨A, good, h_step_31642⟩ := sound g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, aux_sym_7209 A h_step_31642⟩
  · obtain ⟨k, m, c, valid, small, h_step_31642⟩ := complete _ n A h₂ deg aux_sym_8326 good
    obtain ⟨x, hx, aux_sym_7209⟩ := (search α n _ (H n)).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, aux_sym_7209 A h_step_31642⟩

end AuxNs4304
