module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

def numberFieldPolyFinrankDef_52 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K], AuxNs699 F K → 2 ≤ aux_sym_2928 F K → G (aux_sym_2928 F K) < (aux_decl_252 F K).encard →
    ∃ (P : F[X][X]) (t y : K), AuxNs6188 P t y ∧ auxDef_682 P (12 * aux_sym_2928 F K ^ 3) ∧
      aux_decl_136 P ≤ G (aux_sym_2928 F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs929 : Prop := auxDef_520 aux_decl_521 → ∀ G G', Lift G G' → numberFieldPolyFinrankDef_33 G → numberFieldPolyFinrankDef_2 G →
  auxDef_1089 G → numberFieldPolyFinrankDef_52 G'

end AuxNs3019.AuxNs6255
