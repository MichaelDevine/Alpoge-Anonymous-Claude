module
public import Proofs.Galois.GaloisIntermediateFieldNumberField8
public import Proofs.MvPolynomial.MvpolyPolyMatrix35
public import Proofs.Matrix.MatrixComplexEventually3
public import Proofs.Matrix.MatrixComplexContinuous
public import Proofs.Matrix.MatrixDetComplex31
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3
public import Proofs.MvPolynomial.MvpolyMatrixDet71
public import Proofs.MvPolynomial.MvpolyMatrixComplex9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open MvPolynomial Matrix

def matrixComplexDerivDef_27 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : auxDef_8359 g → ℂ, ‖t‖ < ε → AuxNs1421 (matrixComplexSumDef_16 τ t)) ∧
    ContDiffOn ℂ 1 (matrixComplexDef_41 M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
    Function.Injective (fderiv ℂ (matrixComplexDef_41 M τ) (0, z₀, 1, 1))

def matrixComplexNhdsDef (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
    (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
    ∀ U ∈ nhds ((0, z₀, 1, 1) : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
      ∃ O ∈ nhds (matrixComplexDef_45 M τ z₀),
        zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∩ O ⊆ matrixComplexDef_41 M τ '' U

def matrixComplexNhdsDef_8 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
    (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
    ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
      (∀ p ∈ K, AuxNs1421 p.1) ∧ ∃ O ∈ nhds (matrixComplexDef_45 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), AuxNs1421 τ' →
          aux_sym_534 M τ' z s r ∈ O →
          ∃ p ∈ K, aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2 = aux_sym_534 M τ' z s r

def matrixComplexEventuallyDef_3 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
    (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
    ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, AuxNs1421 p.1 →
      aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2 = matrixComplexDef_45 M τ z₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, AuxNs1421 q.1 →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), AuxNs1421 τ'' ∧
          aux_sym_534 M τ'' z' s' r' = aux_sym_534 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def matrixComplexNormDef_12 (g : ℕ) (c : ℝ) (M₁ : ℕ) : Prop :=
  ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      (∃ c' : aux_sym_10374 g M, δ ≤ ‖matrixComplexDef_138 M τ c'‖) ∧
      (∀ c' : aux_sym_10374 g M, ‖matrixComplexDef_138 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
        ‖eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def matrixComplexDef_165 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' →
      (∀ p q, matrixComplexDef_174 N τ τ' (aux_sym_728 τ M p q) (aux_sym_728 τ' M p q)) →
        ∀ z, ∃ z', matrixComplexDef_174 N τ τ' z z'

def matrixComplexDef_148 (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 (M * N) γ → ∃ ε : aux_sym_10374 g M → ℂ,
        (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧
        ∀ τ, AuxNs1421 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * ε c * aux_sym_3667 M τ z c

def matrixComplexContinuousDef (g N K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 (M * N) γ →
      ∃ (ε : aux_sym_10374 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | AuxNs1421 τ} ∧
        ContinuousOn h {x | AuxNs1421 x.1} ∧
        ∀ τ, AuxNs1421 τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * aux_sym_3667 M τ z c

def matrixDetComplexDef_21 (g K : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * aux_sym_3667 M τ z c) →
            h 0 ^ 2 * A.det = 1

def auxDef_3786 : Prop :=
  (∀ g M : ℕ, mvpolyMatrixComplexDef_16 g M) →
    ∀ g M : ℕ, 0 < M → mvpolyMatrixComplexDef_52 g M → mvpolyMatrixComplexDef_10 g M

def auxDef_4918 : Prop :=
  (∀ (g M : ℕ) (hM : 0 < M), mvpolyMatrixRingHomDef_26 g M hM) → mvpolyAlgHomCoeffDef_4 → mvpolyMatrixRingHomDef_7 →
    numberFieldMvpolyMatrixDef_19 → matrixComplexDef_109 → ringHomComplexDef_68 → ringHomCoprimeComplexDef →
    numberFieldRingHomComplexDef → matrixComplexFinsetDef →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → mvpolyMatrixComplexDef_10 g M → numberFieldMvpolyMatrixDef_7 g M →
      matrixComplexOptionDef_3 g M → numberFieldMvpolyMatrixDef_42 g M hM

def auxDef_10887 : Prop :=
  matrixComplexFinsetDef → auxDef_6691 → mvpolyIdealComplexDef_30 →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → matrixComplexDerivDef_27 g M → matrixComplexNhdsDef g M →
      mvpolyMatrixComplexDef_5 g M

def auxDef_631 : Prop :=
  matrixComplexDistDef_5 → ∀ g M : ℕ, 0 < M → matrixComplexDef_143 g M →
    matrixComplexOptionDef_3 g M → matrixComplexDerivDef_27 g M

def auxDef_944 : Prop :=
  matrixComplexFinsetDef → ∀ g M : ℕ, 0 < M → 4 ∣ M → complexFinsetEvalDef_4 g M →
    matrixComplexNhdsDef_2 g M → matrixComplexNhdsDef g M

def auxDef_431 : Prop :=
  matrixComplexContinuousDef_3 → ∀ g M : ℕ, 0 < M → matrixComplexNhdsDef_8 g M →
    matrixComplexEventuallyDef_3 g M → matrixComplexNhdsDef_2 g M

def auxDef_6509 : Prop :=
  matrixComplexContinuousDef_3 → matrixComplexDef_74 → matrixComplexDef_55 →
    ∀ (g : ℕ) (c : ℝ), 0 < c → matrixComplexDef_209 g c → ∀ M₁ : ℕ, matrixComplexNormDef_12 g c M₁ →
      ∀ M : ℕ, 0 < M → 4 ∣ M → M₁ ≤ M → matrixComplexNhdsDef_8 g M

def auxDef_8689 : Prop :=
  matrixComplexDef_192 → matrixComplexDerivDef_8 → matrixComplexContinuousDef_4 → matrixComplexDerivDef_30 → matrixComplexDef_117 →
    matrixComplexDef_80 → matrixComplexDef_154 →
    ∀ g K K₂ : ℕ, 0 < K → 0 < K₂ → matrixComplexDef_165 g 2 K →
      matrixComplexContinuousDef g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → matrixComplexEventuallyDef_3 g M

def auxDef_7255 : Prop :=
  matrixComplexDef_192 → matrixComplexDerivDef_8 → matrixComplexContinuousDef_4 → matrixComplexDerivDef_30 → matrixComplexDef_117 →
    matrixComplexDef_80 → matrixComplexDef_154 → auxDef_5155 →
    ∀ g K₁ K₂ K₃ : ℕ, 0 < K₁ → 0 < K₂ → 0 < K₃ → matrixComplexDef_165 g 2 K₁ →
      matrixComplexDef_148 g 2 K₂ → matrixDetComplexDef_21 g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → matrixComplexOptionDef_4 g M

end aux_sym_5167.aux_sym_6953.AuxNs6654
