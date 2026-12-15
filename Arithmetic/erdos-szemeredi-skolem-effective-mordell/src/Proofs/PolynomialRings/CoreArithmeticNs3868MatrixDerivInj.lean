module
public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
public import Proofs.PolynomialRings.AbelianHeightsMatrix34
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred196
public import Proofs.CoreArithmetic.AbelianHeightsContMatrixAbs
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetExistsPart2
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixEqPred14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open MvPolynomial Matrix

def IsMatrixDerivInjExistsPred2 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : matrixDef_580 g → ℂ, ‖t‖ < ε → Siegel (matrixSumMatrixDef_22 τ t)) ∧
    ContDiffOn ℂ 1 (matrixDef_220 M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
    Function.Injective (fderiv ℂ (matrixDef_220 M τ) (0, z₀, 1, 1))

def IsMatrixExistsPred14 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
    (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
    ∀ U ∈ nhds ((0, z₀, 1, 1) : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
      ∃ O ∈ nhds (matrixDef_232 M τ z₀),
        zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∩ O ⊆ matrixDef_220 M τ '' U

def IsCompactMatrixExistsPred2 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
    (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
    ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
      (∀ p ∈ K, Siegel p.1) ∧ ∃ O ∈ nhds (matrixDef_232 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel τ' →
          matrixDef_34 M τ' z s r ∈ O →
          ∃ p ∈ K, matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2 = matrixDef_34 M τ' z s r

def IsMatrixEventuallyPred4 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
    (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
    ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, Siegel p.1 →
      matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2 = matrixDef_232 M τ z₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, Siegel q.1 →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
          matrixDef_34 M τ'' z' s' r' = matrixDef_34 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def IsMatrixExpNormExistsPred4 (g : ℕ) (c : ℝ) (M₁ : ℕ) : Prop :=
  ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
      (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
        ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def IsMatrixExistsPred214 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' →
      (∀ p q, IsMatrixExistsPred224 N τ τ' (polynomialRingsDef_88 τ M p q) (polynomialRingsDef_88 τ' M p q)) →
        ∀ z, ∃ z', IsMatrixExistsPred224 N τ τ' z z'

def IsMatrixExistsPred194 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 (M * N) γ → ∃ ε : CoreArithmeticNs3768 g M → ℂ,
        (∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A *ᵥ z) c = h z * ε c * matrixDef_362 M τ z c

def IsContMatrixAbsExistsPred (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 (M * N) γ →
      ∃ (ε : CoreArithmeticNs3768 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | Siegel τ} ∧
        ContinuousOn h {x | Siegel x.1} ∧
        ∀ τ, Siegel τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * matrixDef_362 M τ z c

def IsMatrixDetLtPred4 (g K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A *ᵥ z) c = h z * matrixDef_362 M τ z c) →
            h 0 ^ 2 * A.det = 1

def IsPolynomialRingsLtPred48 : Prop :=
  (∀ g M : ℕ, IsMvpolyPolyMatrixExistsPred44 g M) →
    ∀ g M : ℕ, 0 < M → IsMvpolyPolyMatrixExistsPred158 g M → IsMvpolyPolyMatrixExistsPred40 g M

def IsPolynomialRingsLtPred60 : Prop :=
  (∀ (g M : ℕ) (hM : 0 < M), IsMvpolyPolyMatrixMemPred2 g M hM) → IsMvpolyPolyExistsPred190 → IsMvpolyPolyMatrixLtPred2 →
    IsMvpolyPolyIdealExistsPred34 → IsMatrixExistsPred126 → IsPolynomialRingsMemPred38 → IsCoprimeExistsPred22 →
    PolynomialRingsStruct22 → IsMatrixExistsPred114 →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → IsMvpolyPolyMatrixExistsPred40 g M → IsMvpolyPolyIdealExistsPred6 g M →
      IsMatrixExistsPred18 g M → IsMvpolyPolyMatrixExistsPred110 g M hM

def IsPolynomialRingsLtPred132 : Prop :=
  IsMatrixExistsPred114 → IsPrimeLtPred4 → MvpolyPolyIdealStruct66 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → IsMatrixDerivInjExistsPred2 g M → IsMatrixExistsPred14 g M →
      IsMvpolyPolyMatrixExistsPred26 g M

def IsPolynomialRingsLtPred2 : Prop :=
  IsMatrixNormExistsPred8 → ∀ g M : ℕ, 0 < M → IsMatrixExistsPred184 g M →
    IsMatrixExistsPred18 g M → IsMatrixDerivInjExistsPred2 g M

def IsPolynomialRingsLtPred10 : Prop :=
  IsMatrixExistsPred114 → ∀ g M : ℕ, 0 < M → 4 ∣ M → IsPolynomialRingsExistsPred210 g M →
    IsMatrixExistsPred36 g M → IsMatrixExistsPred14 g M

def IsPolynomialRingsLtPred : Prop :=
  IsContMatrixAbsEqPred → ∀ g M : ℕ, 0 < M → IsCompactMatrixExistsPred2 g M →
    IsMatrixEventuallyPred4 g M → IsMatrixExistsPred36 g M

def IsPolynomialRingsLePred94 : Prop :=
  IsContMatrixAbsEqPred → IsMatrixExistsPred84 → IsMatrixNeZeroPred4 →
    ∀ (g : ℕ) (c : ℝ), 0 < c → IsMatrixExistsPred262 g c → ∀ M₁ : ℕ, IsMatrixExpNormExistsPred4 g c M₁ →
      ∀ M : ℕ, 0 < M → 4 ∣ M → M₁ ≤ M → IsCompactMatrixExistsPred2 g M

def IsPolynomialRingsLtPred110 : Prop :=
  IsMatrixLtPred48 → IsDiffMatrixExistsPred2 → IsContMatrixExistsPred → IsDiffMatrixExistsPred16 → IsMatrixExistsPred136 →
    IsMatrixExistsPred90 → IsMatrixExistsPred202 →
    ∀ g K K₂ : ℕ, 0 < K → 0 < K₂ → IsMatrixExistsPred214 g 2 K →
      IsContMatrixAbsExistsPred g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → IsMatrixEventuallyPred4 g M

def IsPolynomialRingsLtPred90 : Prop :=
  IsMatrixLtPred48 → IsDiffMatrixExistsPred2 → IsContMatrixExistsPred → IsDiffMatrixExistsPred16 → IsMatrixExistsPred136 →
    IsMatrixExistsPred90 → IsMatrixExistsPred202 → IsMatrixNeZeroPred6 →
    ∀ g K₁ K₂ K₃ : ℕ, 0 < K₁ → 0 < K₂ → 0 < K₃ → IsMatrixExistsPred214 g 2 K₁ →
      IsMatrixExistsPred194 g 2 K₂ → IsMatrixDetLtPred4 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → IsMatrixEqPred14 g M

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
