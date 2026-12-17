module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation72

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

def numberFieldDerivationPolyDef_7 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y f : K) (D : Derivation F K K) (g : ℕ) (H : ℝ), AuxNs6188 P t y → D t = 1 → auxDef_682 P g →
    aux_decl_136 P ≤ H → aux_sym_96 F t y g H f → ∀ m : ℕ,
      aux_sym_96 F t y (G g * (m + 1)) (G g * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f)

def auxDef_9688 : Prop := numberFieldPolyDef_7 → numberFieldDerivationPolyDef_7 fun g => auxDef_9090^[4] (g + 1)

def auxDef_8622 : Prop := auxDef_9688 → auxDef_9056

def auxDef_12508 : Prop := numberFieldPolyDef_7 → auxDef_9688 →
  auxDef_12367 → auxDef_9056

end AuxNs3019.AuxNs6255
