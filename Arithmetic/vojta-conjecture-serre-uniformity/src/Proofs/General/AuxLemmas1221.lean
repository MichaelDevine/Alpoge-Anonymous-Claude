import Proofs.General.AuxLemmas1238
import Proofs.General.AuxLemmas1220
import Proofs.NumberField.NumberFieldFinrankIdealLe14

namespace AuxNs3512

theorem aux_lem_11626 {a e b : ℕ} (h : GaloisImagesInternal.aux_sym_4781 (aux_sym_4157.aux_sym_8097 2 a) (2 ^ e)) (h₁ : 9 ≤ e) (h₂ : e ≤ a)
    (h₃ : a + e + 36 ≤ b) : GaloisImagesInternal.auxDef_122 (2 ^ 2 ^ b) := mono (aux_decl_56 _ _ h) (aux_le_lem_15 h₁ h₂ h₃)

theorem aux_sym_250 : GaloisImagesInternal.auxDef_122 (2 ^ 2 ^ 2 ^ 20) :=
  aux_lem_11626 (of_number_field_lem_92 (aux_sym_5167.aux_sym_10058.aux_sym_388.AuxNs5527.aux_lem_24952 10)) (by norm_num) (by norm_num) (by norm_num)

end AuxNs3512
