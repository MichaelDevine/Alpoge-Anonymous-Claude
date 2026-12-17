import Proofs.NumberField.NumberFieldFinsetIUnion3
import Proofs.NumberField.NumberFieldFinrankAlgHom9
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealEq3
import Proofs.Galois.GaloisNumberFieldPlaceEq6
import Proofs.Galois.GaloisNumberFieldIdealEq

section

namespace aux_sym_4781.aux_sym_2335.AuxNs239
open AuxNs5023

theorem aux_sym_1114 {C : ℕ → ℕ} (core : finrankPrimeDef C) :
    finrankPrimeDef_4 (auxDef_4400 C) ∧ finrankDef_57 (auxDef_4400 C) ∧
      finrankDef_14 (auxDef_4400 C) ∧ finrankDef_74 (auxDef_4400 C) ∧
      numberFieldFinrankCardDef (auxDef_661 (auxDef_4400 C)) :=
  have h := aux_decl_942 core
  ⟨h, aux_lem_16693 h, aux_lem_6232 h, aux_lem_867
      (AuxNs2405.AuxNs247.aux_lem_9546 AuxNs2405.AuxNs247.aux_lem_10933
          AuxNs2405.AuxNs247.aux_lem_11822) h,
    aux_lem_1431 (aux_lem_21480 h)⟩

end aux_sym_4781.aux_sym_2335.AuxNs239
