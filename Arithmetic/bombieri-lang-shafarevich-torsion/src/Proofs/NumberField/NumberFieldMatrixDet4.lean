import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.Scheme.SchemeGaloisIntermediateField

namespace AuxNs4304

open NumberField Height Matrix Module Real SchemeGaloisNs

def numberFieldMatrixDetDef_3 : Prop := ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k : ℕ, k ≠ 0 → ∃ (D : ℕ) (C : ℝ),
  ∀ (K : AuxStruct297) [NumberField K] (X : AuxNs4256 K) (S : Finset (AuxNs5604 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ aux_sym_3628 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, AuxNs6688 X w) → RingHomComplexDerivStruct (U := U) t u → AuxNs2092.K.aux_sym_4990 Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      2 * (logHeight z.y / finrank ℚ L) ≤
        (g + ε) * ((∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) + C

end AuxNs4304
