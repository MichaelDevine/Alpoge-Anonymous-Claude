module
public import Proofs.NumberField.NumberFieldFinrank6

@[expose] public section

namespace aux_sym_5167.V.aux_sym_388.AuxNs3439

open aux_sym_4157 NumberField Height Module aux_sym_5167.V.aux_sym_7037

def auxDef_1109 : Prop :=
  auxDef_9374 → ∀ G : ℕ → ℕ, aux_sym_8606 G → aux_sym_8606 (aux_decl_968 G) ∧ ∀ b, G b ≤ aux_decl_968 G b

def auxDef_2437 : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → AuxNs2905 G (auxDef_4561 G) → AuxNs2905 H (auxDef_4561 H)

def AuxNs2010 : Prop := AuxNs5666.AuxNs2010

def AuxNs1176 : Prop := AuxNs5666.AuxNs1176

def auxDef_11258 : Prop := AuxNs5666.auxDef_11258

end aux_sym_5167.V.aux_sym_388.AuxNs3439
