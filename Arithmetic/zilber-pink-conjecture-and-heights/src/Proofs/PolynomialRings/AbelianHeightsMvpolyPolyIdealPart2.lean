module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred232

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial

def MvpolyPolyIdealStruct38 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ), P.IsPrime →
    (∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 →
      ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → ι → ℂ) (w₀ : Fin d → ℂ),
        IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
        Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ P ∧
        ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ P ∩ O ⊆ Φ '' V) →
    Algebra.Smooth ℂ (Localization.Away (Ideal.Quotient.mk P h))

def IsPolynomialRingsExistsPred370 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    haveI : NeZero M := ⟨hM.ne'⟩
    ∀ s, IsPolynomialRingsPropPred56 s → ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_90 g M),
      eval x (mvpolyPolyDef_1362 M s) ≠ 0 →
        ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → CoreArithmeticNs3768 g M → ℂ)
          (w₀ : Fin d → ℂ), IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
          Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ (mvpolyPolyIdealDef_90 g M) ∧
          ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ (mvpolyPolyIdealDef_90 g M) ∩ O ⊆ Φ '' V

def IsPolynomialRingsExistsPred246 : Prop :=
  ∀ (g M : ℕ) [NeZero M], 4 ∣ M → ∀ v : (Fin g → Fin 2) × (Fin g → Fin 2),
    ∃ u : (Fin g → Fin 4) × (Fin g → Fin 4), (∀ j, (u.1 j : ℕ) % 2 = v.1 j ∧
      (u.2 j : ℕ) % 2 = v.2 j) ∧ X (polynomialRingsDef_1192 M u) ∉ mvpolyPolyIdealDef_90 g M

end Arithmetic2.AbelianHeights
