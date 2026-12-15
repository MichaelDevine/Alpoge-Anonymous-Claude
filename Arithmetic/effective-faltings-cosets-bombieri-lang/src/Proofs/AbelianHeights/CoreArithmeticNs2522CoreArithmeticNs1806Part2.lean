import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open NumberField Height Matrix Module Real

def CoreArithmeticNs1806 (g M d D A : ℕ) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (X : SchemesCurvesStruct128 K) (S : Finset (primeSpectrumDef_50 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (schemesCurvesDef_674 X) → _)
    (u : _ →+ SchemesCurvesGaloisNs2 X σ), finrank ℚ K ≤ d → schemesCurvesDef_674 X = g →
      (∀ w ∉ S, IsSchemesCurvesPropPred20 X w) → SchemesCurvesStruct172 (U := U) t u →
    ∃ (L : schemesCurvesDef_174) (_ : NumberField L) (z : WittSubspaceNs800 (8 * g) M L)
      (N : Matrix _ (Fin (schemesCurvesDef_674 X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def ConvexMeasureNs1498 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  CoreArithmeticNs1016 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) →
    CoreArithmeticNs1806 g M d (D (g + M + d)) (D (g + M + d) * A)

def IsFinrankMatrixLePred2 (g M d k D A : ℕ) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (X : SchemesCurvesStruct128 K) (S : Finset (primeSpectrumDef_50 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (schemesCurvesDef_674 X) → _)
    (u : _ →+ SchemesCurvesGaloisNs2 X σ) (Ω N : Matrix (Fin (schemesCurvesDef_674 X)) (Fin (schemesCurvesDef_674 X)) ℂ),
      finrank ℚ K ≤ d → schemesCurvesDef_674 X = g →
    (∀ w ∉ S, IsSchemesCurvesPropPred20 X w) → SchemesCurvesStruct172 (U := U) t u → ComplexAnalyticNs12 Ω →
      N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (schemesCurvesDef_674 X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (schemesCurvesDef_674 X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : schemesCurvesDef_174) (_ : NumberField L) (z : WittSubspaceNs800 (schemesCurvesDef_674 X) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def IsComputableExistsPred118 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  CoreArithmeticNs1016 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    IsFinrankMatrixLePred2 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def IsAbelianHeightsExistsPred254 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, CoreArithmeticNs1806 g M d D A

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem core_arithmetic_eq_lem_22790 (p : ConvexMeasureNs1498) (h : IsWittSubspaceNeZeroPred26 M C) : IsAbelianHeightsExistsPred254 := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l =>
    Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

end CoreArithmeticNs2522
