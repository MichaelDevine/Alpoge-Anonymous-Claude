import Proofs.NumberField.NumberFieldFinrankRingHom2

namespace AuxNs4304

open Matrix

variable {g h : ℕ}

def AuxNs5164 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * matrixComplexDef_84 Ω = matrixComplexDef_84 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

def matrixDetComplexDef_67 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j, 2 * h ≤ t → AuxNs6634 Λ W → AuxNs5872 (matrixComplexDef_84 W) j →
  AuxNs4926 j (-J (Fin h) ℤ) t → ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, AuxNs2092.K.aux_sym_4990 Ω ∧ N.det ≠ 0 ∧
    (∀ z, N *ᵥ z ∈ Λ → z ∈ auxDef_170 Ω) ∧ (∀ z ∈ auxDef_170 Ω, (H t).factorial • N *ᵥ z ∈ Λ) ∧
      AuxNs5164 Ω W (H t).factorial

def numberFieldMatrixFinrankDef_11 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k n : ℕ) (L : SchemeGaloisNs.AuxStruct297) [NumberField L]
  (z : AuxNs4635 g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → Module.finrank ℚ L ≤ n → AuxNs2092.K.aux_sym_4990 W →
  AuxNs3430 n W → AuxNs5164 z.Ω W k → AuxNs3430 (H n) z.Ω

end AuxNs4304
