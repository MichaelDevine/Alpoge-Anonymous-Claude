import Proofs.General.AuxLemmas239
import Proofs.General.LogLe10

set_option autoImplicit false

namespace AuxNs4446
open aux_sym_5167.AuxNs395

theorem aux_sym_8315 : AuxNs5905 fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := by
  have three : ∀ x, aux_sym_4157.aux_sym_8097 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  have h := aux_lem_31764 aux_sym_5167.aux_sym_10058.aux_sym_5681.aux_lem_21760 _ aux_lem_10243
  simp only [three] at h
  exact h

theorem aux_lem_22868 : numberFieldFinrankDef_13 := aux_lem_27843 aux_sym_8315

theorem aux_lem_29584 : numberFieldFinrankFinsetDef_28 := aux_lem_19570 aux_sym_8315

theorem aux_lem_13432 : weierstrassNumberFieldFinrankDef_60 := aux_lem_1441 aux_sym_8315

theorem aux_lem_2752 : numberFieldFinrankOptionDef := aux_lem_32445 aux_sym_8315

end AuxNs4446
