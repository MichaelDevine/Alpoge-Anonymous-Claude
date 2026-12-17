module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank22
public import Proofs.NumberField.NumberFieldPlaceValuationLe7
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq5

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_1658 (hN : auxDef_9945) (hG : auxDef_8138) :
    auxDef_4580 :=
  hG _ hN

theorem aux_sym_6915 (B : ℕ → ℕ → ℕ) (d : ℕ) : 0 < finsetSumDef_8 B d :=
  Nat.mul_pos d.succ_pos (Nat.succ_pos _)

theorem aux_lem_30783 (hN : auxDef_9945) (hG : auxDef_8138)
    (hF : auxDef_2576) (hD : auxDef_2646) :
    auxDef_1960 := fun A C hA hC ↦
  hD _ aux_lem_15509 (hF A C _ (aux_sym_6915 _) aux_sym_4315 hC
    (aux_lem_1658 hN hG) hA)

theorem aux_lem_15860 (hN : auxDef_9945) (hG : auxDef_8138)
    (hF : auxDef_2576) (hD : auxDef_301) : auxDef_605 :=
  fun A C hA hC ↦ hD _ (hF A C _ (aux_sym_6915 _) aux_sym_4315 hC
    (aux_lem_1658 hN hG) hA)

end AuxNs3019
