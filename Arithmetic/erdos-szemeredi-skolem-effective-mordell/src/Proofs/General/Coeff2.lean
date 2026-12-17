module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank15
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open AuxNs4886

def AuxNs3544 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g), m.AuxNs315 →
  AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) → m.ringHomComplexLogDef ≠ ⊥

def auxDef_10365 : Prop := AuxNs1400 → AuxNs2730 → AuxNs2346 → AuxNs3966 → AuxNs3762 → AuxNs3544

def auxDef_8227 : Prop := AuxNs2346 → AuxNs1853 → AuxNs6112 → aux_sym_183 → aux_sym_270 → AuxNs3544 → numberFieldFinrankAlgHomDef_27 →
  ∀ R C C', intermediateFieldNumberFieldMatrixDef R C → finrankDef_11 C' → AuxNs6221

end aux_sym_5167.aux_sym_6953.Dual
