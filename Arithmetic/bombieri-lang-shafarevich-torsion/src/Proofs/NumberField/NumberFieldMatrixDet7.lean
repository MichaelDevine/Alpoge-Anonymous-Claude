import Proofs.NumberField.NumberFieldMvpolyMatrix42
import Proofs.Scheme.SchemeGaloisIntermediateField

namespace AuxNs4304

open NumberField Height Matrix Module Real SchemeGaloisNs

def AuxNs3099 (g M d D A : ℕ) : Prop :=
  ∀ (K : AuxStruct297) [NumberField K] (X : AuxNs4256 K) (S : Finset (AuxNs5604 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ aux_sym_3628 X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, AuxNs6688 X w) → RingHomComplexDerivStruct (U := U) t u →
    ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def AuxNs4722 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  AuxNs1855 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → AuxNs3099 g M d (D (g + M + d)) (D (g + M + d) * A)

def numberFieldMatrixDetDef_17 (g M d k D A : ℕ) : Prop :=
  ∀ (K : AuxStruct297) [NumberField K] (X : AuxNs4256 K) (S : Finset (AuxNs5604 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ aux_sym_3628 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, AuxNs6688 X w) → RingHomComplexDerivStruct (U := U) t u → AuxNs2092.K.aux_sym_4990 Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : AuxStruct297) (_ : NumberField L) (z : AuxNs4635 (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def computableDef_99 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  AuxNs1855 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    numberFieldMatrixDetDef_17 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def auxDef_11397 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, AuxNs3099 g M d D A

def computableDef_74 : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, AuxNs3099 g (M g) d (D g d) (D g d)

end AuxNs4304
