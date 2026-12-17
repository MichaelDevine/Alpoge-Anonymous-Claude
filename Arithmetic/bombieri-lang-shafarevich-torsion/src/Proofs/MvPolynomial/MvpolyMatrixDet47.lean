module
public import Proofs.MvPolynomial.MvpolyMatrixDet71

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

variable {g : ℕ}

def matrixDetComplexDef_71 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (aux_sym_3667 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => aux_sym_3667 M τ w (I s)) z (Pi.single j 1)).det

def matrixComplexDef_86 (g M : ℕ) : Set (aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • aux_sym_5297 M τ) (r • fun c => aux_sym_3667 M τ z c)}

def mvpolyIdealComplexDef_17 (g M : ℕ) : Ideal (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :=
  vanishingIdeal ℂ (matrixComplexDef_86 g M)

def complexFinsetEvalDef : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) →
      (∃ c : aux_sym_10374 g M, x (Sum.inr c) ≠ 0) → x ∈ matrixComplexDef_86 g M

def matrixComplexDistDef_5 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : auxDef_8359 g → ℂ, ‖t‖ < ε → AuxNs1421 (matrixComplexSumDef_16 τ t)) ∧
    ∀ c : aux_sym_10374 g M,
      ContDiffOn ℂ 1 (fun p : (auxDef_8359 g → ℂ) × (Fin g → ℂ) =>
        aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def matrixComplexOptionDef_11 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → aux_sym_10374 g M, matrixDetComplexDef_71 M τ z I ≠ 0

def matrixComplexOptionDef : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → aux_sym_10374 g M, matrixDetComplexDef_71 M τ z I ≠ 0

def auxDef_13905 : Prop :=
  matrixDetComplexDef_61 → matrixComplexDef_142 → matrixDetComplexDef_55 → matrixComplexDistDef_5 →
    matrixComplexOptionDef_11 → matrixComplexOptionDef

def finsetEvalDef_5 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (matrixComplexDef_86 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) →
      (∃ c : aux_sym_10374 g M, x (Sum.inr c) ≠ 0) → x ∈ matrixComplexDef_86 g M

def auxDef_4449 : Prop :=
  matrixDetComplexDef_61 → matrixComplexDef_142 → matrixDetComplexDef_55 → matrixComplexDistDef_5 →
    matrixComplexNormDef_15 → matrixComplexDef_103 → finsetEvalDef_5

def auxDef_2312 : Prop :=
  ∀ g M : ℕ, (mvpolyIdealComplexDef_17 g M).IsPrime

def auxDef_1391 : Prop :=
  matrixComplexDistDef_5 → auxDef_2312

def mvpolyComplexAevalDef_15 : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ mvpolyIdealComplexDef_17 g M

def auxDef_2264 : Prop :=
  auxDef_2312 → mvpolyComplexAevalDef_15 → matrixComplexDef_60 →
    matrixComplexOptionDef → matrixComplexDistDef_4 → matrixComplexDistDef_5 → finsetEvalDef_5 →
      mvpolyIdealComplexDef_19 → mvpolyIdealComplexDef_54 → mvpolyPolyComplexDef_28 →
        mvpolyFinrankIdealDef_4 → complexFinsetEvalDef

end aux_sym_5167.aux_sym_6953
