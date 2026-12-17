module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom26
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly4
public import Proofs.NumberField.NumberFieldFinrankAlgHom7

@[expose] public section

namespace aux_sym_5167.V.aux_sym_388

open aux_sym_4157 NumberField Height Module

def numberFieldFinrankDef_76 : Prop :=
  ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {z : F | logHeight₁ z ≤ B}.Finite ∧ {z : F | logHeight₁ z ≤ B}.ncard ≤ k

def auxDef_12273 : Prop :=
  mvpolySubalgebraAevalDef → mvpolyAevalDef_70 → mvpolyAlgHomDef_6 → auxDef_13192 → intermediateFieldDef_58 → intermediateFieldNumberFieldMvpolyDef_20 → numberFieldDef_137 →
    numberFieldFinrankDef_76 → auxDef_9005 → numberFieldFinrankAlgHomDef_19

end aux_sym_5167.V.aux_sym_388
