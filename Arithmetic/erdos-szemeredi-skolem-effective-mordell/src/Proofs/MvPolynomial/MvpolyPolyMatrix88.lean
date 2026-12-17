module
public import Proofs.Galois.GaloisIntermediateFieldNumberField8
public import Proofs.Matrix.MatrixComplexNhds
public import Proofs.MvPolynomial.MvpolyMatrixComplex9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open MvPolynomial

variable {g M : ℕ}

def mvpolyPolyMatrixDef_4 (g M D : ℕ) : Prop :=
  ∀ I : Option (Fin g) → aux_sym_10374 g M,
    ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℚ), q.Monic ∧
      (∀ (k : ℕ) (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ),
        ((q.coeff k).coeff m).den ∣ D) ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), AuxNs1421 τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * matrixComplexDef_138 M τ c)
            (fun c => (t : ℂ) * aux_sym_3667 M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) *
            (matrixDetComplexDef_71 M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def auxDef_13318 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → mvpolyPolyMatrixDef_8 g M

def auxDef_3245 (L : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    0 < D g M ∧ mvpolyPolyMatrixDef_4 g M (D g M)

def auxDef_10622 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → 0 < N g M ∧ numberFieldMvpolyMatrixDef_11 g M hM (N g M)

def auxDef_12892 : Prop :=
  ∀ g M D : ℕ, 0 < D → mvpolyPolyMatrixDef_4 g M D → mvpolyMatrixComplexDef_11 g M D

def auxDef_5576 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → matrixComplexOptionDef_4 g M

def auxDef_9632 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → continuousOptionDef_2 g M

def auxDef_6806 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → mvpolyMatrixComplexDef_5 g M

def auxDef_1382 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → mvpolyMatrixComplexDef_52 g M

def auxDef_12759 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → mvpolyMatrixComplexDef_10 g M

def auxDef_7833 : Prop :=
  mvpolyPolyIdealDef_17 → mvpolyPolyIdealDef_14 → auxDef_6691 → matrixComplexDef_109 →
    matrixComplexDef_198 → mvpolyIdealComplexDef_20 → matrixComplexFinsetDef →
    ∀ g M : ℕ, 0 < M → 4 ∣ M → mvpolyPolyMatrixDef_8 g M → matrixComplexOptionDef_4 g M →
      continuousOptionDef_2 g M → mvpolyMatrixComplexDef_5 g M →
        mvpolyMatrixComplexDef_52 g M

def auxDef_2044 : Prop :=
  matrixComplexDistDef_5 → ∀ g M : ℕ, 0 < M → matrixComplexOptionDef_4 g M → complexFinsetEvalDef_4 g M →
    matrixComplexNhdsDef_2 g M → continuousOptionDef_2 g M

end aux_sym_5167.aux_sym_6953.AuxNs6654
