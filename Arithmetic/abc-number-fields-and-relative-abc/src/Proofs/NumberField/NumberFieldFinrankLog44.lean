import Proofs.NumberField.NumberFieldMvpolyFinrank134

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField IsDedekindDomain Module

def numberFieldFinrankLogDef_28 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ numberFieldFinrankLogDef_102 F ∧
  (∀ B B' : ℕ, B ≤ B' → auxDef_26 B F ≤ auxDef_26 B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ auxDef_26 B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + numberFieldFinrankLogDef_102 F) ≤ auxDef_26 B F) ∧
  ∀ B c : ℕ, c * auxDef_26 B F ≤ auxDef_26 (c * B) F

end aux_sym_5167.aux_sym_10058
