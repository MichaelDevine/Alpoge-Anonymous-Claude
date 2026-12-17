import Proofs.NumberField.NumberFieldFinrankPrime2

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxNs6373
open aux_sym_5167 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs3439 aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219 AuxNs5023

def auxDef_4682 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, AuxNs2405.AuxNs247.AuxNs3995 → finrankPrimeDef C → finrankPrimeDef_4
      (auxDef_14010 C)

def auxDef_9324 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, finrankPrimeDef_4 C → finrankDef_57 C

def auxDef_9555 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, finrankDef_57 C → finrankDef_14 C

def auxDef_14092 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, AuxNs2405.AuxNs247.primeDef_108 → finrankPrimeDef_4 C → finrankDef_74
      C

def auxDef_5083 : Prop := ∀ C : ℕ → ℕ → ℕ, AuxNs2405.AuxNs247.AuxNs3424 →
    AuxNs2405.AuxNs247.AuxNs1854 →
  finrankPrimeDef_4 C → numberFieldFinrankPrimeDef_11 (finsetSumDef_47 C)

def auxDef_476 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, numberFieldFinrankPrimeDef_11 C → numberFieldFinrankCardDef C

end aux_sym_4781.aux_sym_2335.AuxNs6373
