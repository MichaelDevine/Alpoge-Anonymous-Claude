import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation87

section

namespace aux_sym_5167.V.aux_sym_388

open aux_sym_4157 NumberField Height MvPolynomial Module

def numberFieldPolyFinrankDef_27 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def numberFieldSumDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

end aux_sym_5167.V.aux_sym_388
