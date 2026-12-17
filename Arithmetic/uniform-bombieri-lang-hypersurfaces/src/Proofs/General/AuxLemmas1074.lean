module
public import Proofs.NumberField.NumberFieldFinrankIdeal21
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank21

@[expose] public section

namespace AuxNs3019

theorem aux_lem_19025 : numberFieldFinrankIdealDef_8 := by
  intro K _ _ S S₀ hS h_step_11691 hsum
  obtain ⟨_, _, _, l, hl, h_step_34078, _, hlb, q, hq, hlq, hnorm, _⟩ :=
    number_field_finrank_le_of_finset_lem_2 (K := K) hS h_step_11691 hsum
  exact ⟨l, hl, h_step_34078, hlb, q, hq, hlq, hnorm⟩

end AuxNs3019
