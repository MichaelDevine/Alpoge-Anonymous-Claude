import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone

namespace CoreArithmeticNs2522

open NumberField Height Matrix Module Real SchemesCurvesGaloisNs4

def CoreArithmeticNs1806 (g M d D A : ℕ) : Prop :=
  ∀ (K : AlgClosureLoc10) [NumberField K] (X : SchemesCurvesNs602 K) (S : Finset (ArtinGaloisNs2550 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ ArtinGaloisNs1088 X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, ArtinGaloisNs3078 X w) → SchemesCurvesStruct78 (U := U) t u →
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def ConvexMeasureNs1498 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  CoreArithmeticNs1016 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → CoreArithmeticNs1806 g M d (D (g + M + d)) (D (g + M + d) * A)

def IsFinrankMatrixLePred2 (g M d k D A : ℕ) : Prop :=
  ∀ (K : AlgClosureLoc10) [NumberField K] (X : SchemesCurvesNs602 K) (S : Finset (ArtinGaloisNs2550 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ ArtinGaloisNs1088 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, ArtinGaloisNs3078 X w) → SchemesCurvesStruct78 (U := U) t u → CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def IsComputableExistsPred118 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  CoreArithmeticNs1016 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    IsFinrankMatrixLePred2 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def IsAbelianHeightsExistsPred254 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, CoreArithmeticNs1806 g M d D A

def IsComputableExistsPred90 : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, CoreArithmeticNs1806 g (M g) d (D g d) (D g d)

end CoreArithmeticNs2522
