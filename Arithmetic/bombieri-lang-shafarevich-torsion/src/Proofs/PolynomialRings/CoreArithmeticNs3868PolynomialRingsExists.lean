module
public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred84
public import Proofs.PolynomialRings.AbelianHeightsMatrix878
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixEqPred14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open MvPolynomial Matrix

variable {g M : ℕ}

def IsPolynomialRingsExistsPred98 (g M : ℕ) : Prop :=
  ∀ x ∈ closure (IsMvpolyPolyIdealExistsPred84 g M),
    (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
      eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) →
    (∃ c : CoreArithmeticNs3768 g M, x (Sum.inr c) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred84 g M

def IsMatrixExistsPred88 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CoreArithmeticNs3768 g M, matrixDef_878 M τ z I ≠ 0

def IsMatrixExpNormExistsPred2 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
      (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
        ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def IsMatrixExistsPred198 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' →
    (∀ p q, IsMatrixExistsPred224 2 τ τ' (polynomialRingsDef_88 τ M p q) (polynomialRingsDef_88 τ' M p q)) →
      ∀ z, ∃ z', IsMatrixExistsPred224 2 τ τ' z z'

def IsMatrixExistsPred134 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → IsMatrixMatrixExistsPred16 M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      CoreArithmeticNs3394 (M * 2) γ ∧ τ' = matrixMatrixDef_20 γ τ

def IsMatrixExistsPred192 (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, Siegel τ₁ → Siegel τ₂ → IsMatrixMatrixExistsPred16 M τ₁ τ₂ →
    ∀ z, ∃ z', IsMatrixExistsPred224 M τ₁ τ₂ z z'

def IsMvpolyPolyMatrixExistsPred164 (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ y : CoreArithmeticNs3768 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (CoreArithmeticNs3768 g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (matrixMatrixDef_128 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixMatrixDef_128 2 τ z

def IsMvpolyPolyMatrixEqZeroPred6 (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (CoreArithmeticNs3768 g N) ℂ), Siegel τ →
      G.IsHomogeneous k →
      (∀ p q, eval (matrixMatrixDef_128 N τ (polynomialRingsDef_88 τ (m g N k) p q)) G = 0) →
        ∀ z, eval (matrixMatrixDef_128 N τ z) G = 0

def IsMatrixExistsPred20 (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CoreArithmeticNs3394 (M * N) γ → ∃ ε : CoreArithmeticNs3768 g M → ℂ,
        (∀ c c', IsMatrixLinearDvdPred2 M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, matrixDef_362 M (matrixMatrixDef_20 γ τ) (A *ᵥ z) c = h z * ε c * matrixDef_362 M τ z c

def IsPolynomialRingsLtPred116 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsPolynomialRingsExistsPred210 g M

def IsPolynomialRingsLtPred108 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsMatrixExistsPred192 g M

def IsPolynomialRingsLtPred76 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → IsMvpolyPolyMatrixExistsPred6 g M hM

def polynomialRingsDef_158 (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def polynomialRingsDef_416 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def polynomialRingsDef_924 (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def IsPolynomialRingsEqPred516 : Prop :=
  IsMatrixExistsPred20 fun _ N => 2 * N

def IsPolynomialRingsLtPred28 : Prop :=
  IsMatrixLtPred48 → IsMatrixNeZeroPred4 → IsMatrixExistsPred10 →
    IsMatrixExistsPred238 → IsMatrixExistsPred118 → IsMatrixExistsPred64 →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), IsMvpolyPolyMatrixExistsPred164 k →
      IsMvpolyPolyMatrixEqZeroPred6 m → IsMatrixExistsPred20 K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → IsMatrixExistsPred192 g M

def IsPolynomialRingsLePred2 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixDetExistsPred50 → IsMatrixNormExistsPred8 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → IsMatrixExistsPred262 g c →
      (∀ M : ℕ, B ≤ M → IsMatrixExistsPred88 g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → IsMatrixExistsPred18 g M

def IsPolynomialRingsLePred106 : Prop :=
  IsMatrixDetMemPred8 → IsMatrixDetExistsPred50 → IsMatrixNormExistsPred8 →
    IsMatrixExistsPred122 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → IsMatrixExistsPred262 g c →
      (∀ M : ℕ, B ≤ M → IsMatrixExpNormExistsPred2 g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → IsPolynomialRingsExistsPred98 g M

def IsPolynomialRingsLtPred142 : Prop :=
  IsPrimeEqPred18 → IsMvpolyPolyExistsPred272 → IsMatrixNormExistsPred6 → IsMatrixNormExistsPred8 →
    MvpolyPolyIdealStruct32 → MvpolyPolyIdealStruct138 → IsMvpolyPolyIrredNeZeroPred →
    MvpolyPolyIdealStruct150 →
    ∀ g M : ℕ, 0 < M → IsMatrixExistsPred184 g M → IsMatrixExistsPred18 g M →
      IsPolynomialRingsExistsPred98 g M → IsPolynomialRingsExistsPred210 g M

def IsPolynomialRingsLtPred128 : Prop :=
  IsMatrixExistsPred114 → IsCoprimeLtPred2 → IsMatrixNeZeroPred4 → IsNormLtPred2 →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → IsPolynomialRingsExistsPred210 g M → IsMatrixExistsPred192 g M →
      IsMatrixCoprimeEqZeroPred g M hM → IsMatrixCoprimeExistsPred g M hM

def IsPolynomialRingsLePred108 : Prop :=
  IsPolynomialRingsLePred2 → IsPolynomialRingsLePred106 → IsPolynomialRingsLtPred142 →
  IsMvpolyPolyExistsPred272 →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → IsMatrixExistsPred184 g M) →
      IsPolynomialRingsLtPred88 c →
      (∀ g M : ℕ, B g ≤ M → IsMatrixExistsPred88 g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → IsMatrixExpNormExistsPred2 g (c g) M) →
      IsPolynomialRingsLtPred116 (polynomialRingsDef_158 L B B')

def IsPolynomialRingsEqPred74 : Prop :=
  IsPolynomialRingsLtPred128 → IsMatrixPrimeEqPred → IsMvpolyPolyMatrixExistsPred126 → IsMatrixNeZeroPred4 →
    ∀ L L' : ℕ → ℕ, IsPolynomialRingsLtPred116 L → IsPolynomialRingsLtPred108 L' →
      IsPolynomialRingsLtPred76 (polynomialRingsDef_924 L L')

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
