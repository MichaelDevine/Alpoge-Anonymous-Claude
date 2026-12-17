module
public import Proofs.NumberField.NumberFieldPlaceMatrixLe38
public import Proofs.NumberField.NumberFieldPlaceFinrank39
public import Proofs.NumberField.NumberFieldMatrixDetLe13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

def aux_decl_933 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := aux_decl_848 aux_decl_705 aux_decl_594 aux_decl_693

def computableDef_136 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_decl_933 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end aux_sym_5167.AuxNs191.AuxNs380
