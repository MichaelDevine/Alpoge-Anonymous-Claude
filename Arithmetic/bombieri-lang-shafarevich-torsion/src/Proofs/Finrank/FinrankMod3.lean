import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.NumberField.NumberFieldMvpolyMatrixLe5

theorem aux_sym_4033.aux_lem_5746 : aux_sym_4033.auxDef_4835 → aux_sym_4033.AuxNs3857 := by
  intro h n d d3 K _ _ S
  obtain ⟨c, h⟩ := h n d (Module.finrank ℚ K) d3
  exact ⟨(aux_sym_4033.AuxNs6211.fin (aux_sym_4033.AuxNs6211.aux_sym_9307 _)).toFinset, fun F f r => (h K rfl S F f r).imp fun a => .imp fun g u => (Set.Finite.mem_toFinset _).2 ⟨aux_sym_4033.AuxNs6211.hom f a g.val, u⟩⟩
