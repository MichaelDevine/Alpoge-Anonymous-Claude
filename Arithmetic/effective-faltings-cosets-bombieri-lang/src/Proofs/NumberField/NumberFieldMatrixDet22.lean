import Proofs.NumberField.NumberFieldMvpolyMatrix73

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open NumberField Height Matrix Module Real

def AuxNs3099 (g M d D A : ℕ) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (X : SchemeStruct7 K) (S : Finset (auxDef_10727 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (auxDef_10826 X) → _)
    (u : _ →+ AuxNs3789 X σ), finrank ℚ K ≤ d → auxDef_10826 X = g →
      (∀ w ∉ S, auxDef_2373 X w) → RingHomComplexDerivStruct2 (U := U) t u →
    ∃ (L : intermediateFieldDef_13) (_ : NumberField L) (z : AuxNs4635 (8 * g) M L)
      (N : Matrix _ (Fin (auxDef_10826 X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def AuxNs4722 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  AuxNs1855 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) →
    AuxNs3099 g M d (D (g + M + d)) (D (g + M + d) * A)

def numberFieldMatrixDetDef_17 (g M d k D A : ℕ) : Prop :=
  ∀ (K : intermediateFieldDef_13) [NumberField K] (X : SchemeStruct7 K) (S : Finset (auxDef_10727 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (auxDef_10826 X) → _)
    (u : _ →+ AuxNs3789 X σ) (Ω N : Matrix (Fin (auxDef_10826 X)) (Fin (auxDef_10826 X)) ℂ),
      finrank ℚ K ≤ d → auxDef_10826 X = g →
    (∀ w ∉ S, auxDef_2373 X w) → RingHomComplexDerivStruct2 (U := U) t u → AuxNs628 Ω →
      N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (auxDef_10826 X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (auxDef_10826 X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : intermediateFieldDef_13) (_ : NumberField L) (z : AuxNs4635 (auxDef_10826 X) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def computableDef_99 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  AuxNs1855 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    numberFieldMatrixDetDef_17 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def auxDef_11397 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, AuxNs3099 g M d D A

end AuxNs4304

end

namespace AuxNs4304

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem aux_lem_29461 (p : AuxNs4722) (h : auxDef_7746 M C) : auxDef_11397 := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l =>
    Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

end AuxNs4304
