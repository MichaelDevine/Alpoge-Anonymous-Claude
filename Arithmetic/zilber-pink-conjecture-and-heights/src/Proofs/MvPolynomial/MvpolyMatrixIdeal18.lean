module
public import Proofs.MvPolynomial.MvpolyMatrixDet71
public import Proofs.MvPolynomial.MvpolyPolyMatrix89
public import Proofs.MvPolynomial.MvpolyMatrixDet32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

def matrixComplexDef_120 (g M : ℕ) : Set (aux_sym_10374 g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * matrixComplexDef_138 M τ c) (fun f => s ^ auxDef_4242 g * auxDef_8630 M τ f)}

def mvpolyIdealComplexDef_25 (g M : ℕ) : Ideal (MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (matrixComplexDef_120 g M)

def matrixComplexDistDef_3 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : auxDef_8359 g → ℂ, ‖t‖ < ε → AuxNs1421 (matrixComplexSumDef_16 τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => auxDef_8630 M (matrixComplexSumDef_16 τ t) f) (Metric.ball 0 ε)

def auxDef_11709 : Prop :=
  ∀ g M : ℕ, (mvpolyIdealComplexDef_25 g M).IsPrime

def auxDef_2423 : Prop :=
  matrixComplexDistDef_4 → matrixComplexDistDef_3 → auxDef_11709

def mvpolyComplexAevalDef_16 : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ mvpolyIdealComplexDef_25 g M

def auxDef_2346 : Prop :=
  mvpolyMatrixLinIndepDef_3 → mvpolyComplexAevalDef_16

def finsetEvalDef_4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (matrixComplexDef_120 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) → x ∈ matrixComplexDef_120 g M

def auxDef_11209 : Prop :=
  matrixDetComplexDef_61 → matrixComplexDef_142 → matrixDetComplexDef_53 → matrixComplexDistDef_4 →
    matrixComplexDistDef_3 → matrixComplexNormDef_15 → finsetEvalDef_4

def complexFinsetEvalDef_5 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_25 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) → x ∈ matrixComplexDef_120 g M

def auxDef_759 : Prop :=
  auxDef_11709 → mvpolyComplexAevalDef_16 → matrixComplexDef_60 →
    matrixComplexDistDef_4 → matrixComplexDistDef_3 → finsetEvalDef_4 → mvpolyIdealComplexDef_19 →
      mvpolyIdealComplexDef_54 → mvpolyPolyComplexDef_28 → mvpolyFinrankIdealDef_4 → complexFinsetEvalDef_5

def auxDef_4727 : Prop :=
  complexFinsetEvalDef_5 → matrixComplexFinsetDef → mvpolyComplexEvalDef_29

end aux_sym_5167.aux_sym_6953
