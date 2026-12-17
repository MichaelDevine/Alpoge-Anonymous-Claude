import Proofs.Matrix.MatrixComplexNorm

namespace AuxNs4304

open AuxNs2092.K Height Module

def numberFieldMatrixFinrankDef_13 (g N c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : V (Fin g)) y x w, aux_sym_4990 Ω → AuxNs352 i y (aux_sym_1156 N Ω) → AuxNs352 i x (aux_sym_296 N Ω a) →
    AuxNs352 i w (aux_decl_207 N Ω a) → (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def AuxNs6593 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * aux_sym_5756 g ≤ N → 4 ∣ N → numberFieldMatrixFinrankDef_13 g N (c g N)

end AuxNs4304
