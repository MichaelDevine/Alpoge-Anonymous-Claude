module
public import Proofs.General.AuxDefs20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual IntermediateField
open scoped NNReal

namespace AuxNs1549

def algHomDef_130 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E]
  [Algebra aux_sym_7787 Ω] (a : F →ₐ[aux_sym_7787] Ω) (b : E →ₐ[aux_sym_7787] Ω) (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  ringHomAlgHomDef_68 a b → AuxNs146 aux_sym_7787 T → AuxNs146 aux_sym_7787 T' → AuxNs146 aux_sym_7787 (Fin.append (a ∘ T) (b ∘ T'))

def auxDef_3781 : Prop := valuationAlgHomNnrealDef_10 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F)
  (T' : Fin g' → E), ValuationNnrealStruct s (aux_sym_6637 w b) T' → AuxNs4021 s.v w (Fin.append (a ∘ T) (b ∘ T')) →
    valuationRingHomAlgHomDef_2 b w (a ∘ T)

end AuxNs1549
end aux_sym_5167.aux_sym_6953.AuxNs4104
