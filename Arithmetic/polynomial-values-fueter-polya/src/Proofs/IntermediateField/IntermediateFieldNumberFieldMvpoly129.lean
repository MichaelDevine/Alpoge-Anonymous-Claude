module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4236

open Polynomial Real Module

def aux_decl_136 (q : ℤ[X]) : ℕ := q.support.sup fun i => (q.coeff i).natAbs

def mvpolyPolyMatrixDef (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (q : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun k : Fin 2 => MvPolynomial.C (γ k 0) * MvPolynomial.X 0 +
    MvPolynomial.C (γ k 1) * MvPolynomial.X 1) (q.homogenize n)

def polyMatrixDetDef_3 (n : ℕ) (p q : ℤ[X]) : Prop :=
  ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, IsUnit γ.det ∧ mvpolyPolyMatrixDef γ n p = q.homogenize n

def polyDef_139 (n : ℕ) (C e : ℝ) : Prop :=
  ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ polyMatrixDetDef_3 n p q ∧ (aux_decl_136 q : ℝ) ≤ C * |(p.discr : ℝ)| ^ e

def auxDef_2004 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C e : ℝ, polyDef_139 n C e

def computableDef_175 : Prop :=
  ∃ C e : ℕ → ℕ, Computable C ∧ Computable e ∧ ∀ n : ℕ, 2 ≤ n → polyDef_139 n (C n) (e n)

def polyProdDef_14 {K : Type} [Field K] (p : ℤ[X]) {n : ℕ} (α : Fin n → K) : Prop :=
  p.map (Int.castRingHom K) = C (p.leadingCoeff : K) * ∏ i, (X - C (α i))

def auxDef_7984 {K : Type} [Field K] (a b c d : K) : K := (a - c) * (b - d) / ((a - d) * (b - c))

def intermediateFieldNumberFieldPolyDef_8 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (L : Type) [Field L] [NumberField L] (α : Fin n → L),
    p ≠ 0 → p.discr ≠ 0 → polyProdDef_14 p α → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
      log |(NumberField.discr L : ℝ)| ≤
        finrank ℚ L * (1 + 2 * log (finrank ℚ L)) * log |(p.discr : ℝ)|

def auxDef_1672 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, c i * ‖(x : ℂ) - α i * y‖ ^ 2

def complexNormSumDef_3 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  (∑ i, c i) * (∑ i, c i * ‖α i‖ ^ 2) - (∑ i, c i * (α i).re) ^ 2

def aux_sym_2299 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  c i * c j * ‖α i - α j‖ ^ 2

def complexFinsetProdDef_6 {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  complexNormSumDef_3 α c ^ (n * (n - 1) / 2) / ∏ i, ∏ j ∈ Finset.Ioi i, aux_sym_2299 α c i j

def expDef_16 (n : ℕ) (M D : ℝ) : ℝ :=
  3 ^ n * (|D| * ((n : ℝ) ^ 2 * exp (4 * M)) ^ (n * (n - 1) / 2)) ^ (1 / ((n : ℝ) - 2))

def logDef_36 (n : ℕ) (A : ℝ) : ℝ :=
  2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)))
    + 1 / ((n : ℝ) - 2)

def expDef_8 (n : ℕ) (A : ℝ) : ℝ :=
  3 ^ n * (n : ℝ) ^ ((n : ℝ) * (n - 1) / (n - 2)) *
    exp (2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * A))

end aux_sym_5167.AuxNs4236
