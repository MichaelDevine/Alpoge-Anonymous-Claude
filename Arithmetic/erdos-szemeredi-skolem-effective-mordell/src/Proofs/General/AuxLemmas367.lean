module
public import Proofs.Computability.ComputableDefs2

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

def auxDef_4463 (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

def auxDef_7986 (A : ℕ → ℕ) : Prop :=
  aux_sym_8606 A ∧ AuxNs5983 A AuxStruct250 ∧ AuxNs5983 A aux_sym_141 ∧ AuxNs5983 A fun G => finsetDef_74 G fun _ => True

def auxDef_13410 (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ A : ℕ → ℕ, auxDef_7986 A → AuxNs5983 (aux_sym_1727^[k] A) P

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
