module
public import Proofs.WittVector.WittGaloisNumberField2
public import Proofs.WittVector.WittMvpolyFinrankDefs
public import Proofs.Matrix.MatrixDetCard2
public import Proofs.WittVector.WittMvpolySubmodule61

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Core


def auxDef_6032 : Prop := aux_sym_7729 → galoisNumberFieldPolyDef_9

def primeDef_66 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs2379 p K) → galoisNumberFieldPolyDef_9 → complexDef_624

def AuxNs4687 : Prop := complexDef_624 → aux_sym_4157.auxDef_2601

end aux_sym_5167.aux_sym_10678.Core
