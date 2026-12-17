module
public import Proofs.MvPolynomial.MvpolyMatrixDet64
public import Proofs.MvPolynomial.MvpolyPolyMatrix77
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

def matrixDetComplexDef_55 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T → finsetDef_323 M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : aux_sym_10374 g M),
            aux_sym_3667 M (matrixComplexDef_22 γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * aux_sym_3667 M τ z c

def auxDef_8486 : Prop :=
  matrixDetComplexDef_61 → matrixComplexDef_158 → matrixSubmoduleComplexDef_6 → matrixComplexDef_61 →
    matrixDetComplexDef_55

def matrixComplexDistDef_4 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : auxDef_8359 g → ℂ, ‖t‖ < ε → AuxNs1421 (matrixComplexSumDef_16 τ t)) ∧
    ∀ c : aux_sym_10374 g M,
      ContDiffOn ℂ 1 (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) (Metric.ball 0 ε)

def matrixComplexDef_128 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0

def matrixComplexDef_126 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    (∃ f : Frame g M, auxDef_8630 M τ f ≠ 0) →
      ∃ f : Frame g M, auxDef_8630 M (matrixComplexDef_22 γ τ) f ≠ 0

def auxDef_3796 : Prop :=
  matrixDetComplexDef_61 → matrixDetComplexDef_55 → matrixComplexDistDef_4 →
    matrixComplexDef_126

def auxDef_14173 : Prop :=
  matrixDetComplexDef_61 → matrixComplexDef_142 → matrixComplexDef_128 →
    matrixComplexDef_126 → matrixComplexDef_60

def matrixComplexNormDef_15 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      (∃ c' : aux_sym_10374 g M, δ ≤ ‖matrixComplexDef_138 M τ c'‖) ∧
      (∀ c' : aux_sym_10374 g M, ‖matrixComplexDef_138 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
        ‖eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def finsetEvalDef_8 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (matrixComplexDef_108 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧ eval x (mvpolyComplexFinsetDef_19 T) ≠ 0) →
        x ∈ matrixComplexDef_108 g M

def auxDef_11494 : Prop :=
  matrixDetComplexDef_61 → matrixComplexDef_142 → matrixDetComplexDef_55 → matrixComplexDistDef_4 →
    matrixComplexNormDef_15 → finsetEvalDef_8

def auxDef_2945 : Prop :=
  ∀ g M : ℕ, (mvpolyIdealComplexDef_29 g M).IsPrime

def auxDef_7258 : Prop :=
  matrixComplexDistDef_4 → auxDef_2945

def mvpolyComplexAevalDef_12 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (aux_sym_10374 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ mvpolyIdealComplexDef_29 g M

def auxDef_7436 : Prop :=
  auxDef_2945 → mvpolyComplexAevalDef_12 → matrixComplexDef_60 → matrixComplexDistDef_4 →
    finsetEvalDef_8 → mvpolyIdealComplexDef_19 → mvpolyIdealComplexDef_54 → mvpolyPolyComplexDef_28 →
      mvpolyFinrankIdealDef_4 → complexFinsetEvalDef_3

def matrixComplexDef_103 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ z : Fin g → ℂ, ∃ c : aux_sym_10374 g 2, aux_sym_3667 2 τ z c ≠ 0

def auxDef_1068 : Prop :=
  matrixComplexDef_103 → matrixComplexFinsetDef

end aux_sym_5167.aux_sym_6953
