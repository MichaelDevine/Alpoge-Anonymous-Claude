module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6
public import Proofs.NumberField.NumberFieldPlaceMvpoly105

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892

def numberFieldFinrankDef_15 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  AuxNs699 F K → 2 ≤ aux_sym_2928 F K → (aux_decl_252 F K).encard ≤ G (aux_sym_2928 F K + finrank ℚ F)

def numberFieldPolyFinrankDef_41 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  AuxNs699 F K → 2 ≤ aux_sym_2928 F K → G (aux_sym_2928 F K) < (aux_decl_252 F K).encard →
    ∃ (P : F[X][X]) (t y : K), AuxNs6188 P t y ∧ auxDef_682 P (G (aux_sym_2928 F K)) ∧
      aux_decl_136 P ≤ G (aux_sym_2928 F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPolyFinrankDef_11 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K), AuxNs699 F K → 2 ≤ aux_sym_2928 F K → AuxNs6188 P t y → auxDef_682 P n → P.IsPrimitive →
    {p : F × F | P.evalEval p.1 p.2 = 0}.encard ≤ G (n + finrank ℚ F)

def intermediateFieldNumberFieldFinrankDef_5 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (T : Set F) (H : ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, aux_sym_4157.ht x ≤ H) →
    Real.log |(discr F : ℝ)| ≤ G (finrank ℚ F) * (1 + H)) ∧
  ∀ H : ℕ, {x : F | aux_sym_4157.ht x ≤ H}.encard ≤ G (finrank ℚ F + H)

def AuxNs2496 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → intermediateFieldNumberFieldFinrankDef_5 G'

def auxDef_8742 : Prop := ∀ G G' : ℕ → ℕ, AuxNs156 5 G G' →
  (auxDef_1089 G → numberFieldPolyFinrankDef_41 G') ∧ (auxDef_8823 G → numberFieldFinrankDef_15 G' ∧ numberFieldPolyFinrankDef_11 G')

end AuxNs3019.AuxNs6255
