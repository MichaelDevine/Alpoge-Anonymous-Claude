module
public import Proofs.MvPolynomial.MvpolyMatrixDet15

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial Complex

variable {g : ℕ}

def matrixComplexDef_77 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : aux_sym_10374 g N → ℂ :=
  fun c => aux_sym_3667 N τ z c

def aux_sym_8733 (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def aux_sym_728 (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • aux_sym_8733 τ p q

def matrixComplexDef_174 (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ matrixComplexDef_77 N τ' z' = κ • matrixComplexDef_77 N τ z

def auxDef_3789 (M N : ℕ) (c c' : aux_sym_10374 g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def matrixComplexExpDef_31 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : aux_sym_10374 g N), τ.IsSymm →
    aux_sym_3667 N τ (z + aux_sym_8733 τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        aux_sym_3667 N τ z c

def matrixComplexDef_192 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → matrixComplexDef_166 M τ τ' →
      matrixComplexDef_174 N τ τ' (aux_sym_728 τ M p q) (aux_sym_728 τ' M p q)

def auxDef_5155 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → AuxNs1421 τ →
    matrixComplexDef_77 N τ z ≠ 0

def matrixComplexDef_117 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → AuxNs1421 τ →
    matrixComplexDef_174 N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • aux_sym_8733 τ p q

def matrixLinIndepComplexDef_2 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → AuxNs1421 τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (matrixComplexDef_77 N τ z) fun j c =>
        fderiv ℂ (fun w => aux_sym_3667 N τ w c) z (Pi.single j 1)

def matrixComplexDef_55 : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → AuxNs1421 τ →
    matrixComplexDef_77 N τ z ≠ 0

def matrixLinIndepComplexDef : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → AuxNs1421 τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (matrixComplexDef_77 N τ z) fun j c =>
        fderiv ℂ (fun w => aux_sym_3667 N τ w c) z (Pi.single j 1)

def mvpolyMatrixComplexDef_50 : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (aux_sym_10374 g N) ℂ), AuxNs1421 τ →
      G.IsHomogeneous k → (∀ p q, eval (matrixComplexDef_77 N τ (aux_sym_728 τ m p q)) G = 0) →
        ∀ z, eval (matrixComplexDef_77 N τ z) G = 0

def mvpolyMatrixComplexDef_46 : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (aux_sym_10374 g N) ℂ), AuxNs1421 τ →
      G.IsHomogeneous k → (∀ p q, eval (matrixComplexDef_77 N τ (aux_sym_728 τ m p q)) G = 0) →
        ∀ z, eval (matrixComplexDef_77 N τ z) G = 0

def mvpolyMatrixComplexDef_54 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ y : aux_sym_10374 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (aux_sym_10374 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (matrixComplexDef_77 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixComplexDef_77 N τ z

def matrixComplexDef_118 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' →
      (∀ p q, matrixComplexDef_174 N τ τ' (aux_sym_728 τ M p q) (aux_sym_728 τ' M p q)) →
        ∀ z, ∃ z', matrixComplexDef_174 N τ τ' z z'

def auxDef_4317 : Prop :=
  mvpolyMatrixComplexDef_46 → auxDef_5155 → mvpolyMatrixComplexDef_54 → matrixComplexDef_118

def matrixComplexDerivDef_8 : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → AuxNs1421 τ → AuxNs1421 τ' →
    (∀ z, ∃ z', matrixComplexDef_174 N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, matrixComplexDef_174 N τ τ' z (F z)

def auxDef_7496 : Prop :=
  matrixComplexDef_117 → matrixLinIndepComplexDef_2 → auxDef_5155 → matrixComplexDerivDef_8

def matrixComplexContinuousDef_4 : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    AuxNs1421 τ → AuxNs1421 τ' → Continuous F → (∀ z, matrixComplexDef_174 N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • aux_sym_8733 τ p q) = F z + μ

def auxDef_9010 : Prop :=
  matrixComplexExpDef_31 → matrixComplexDef_117 → matrixComplexContinuousDef_4

def matrixComplexDerivDef_30 : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → AuxNs1421 τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • aux_sym_8733 τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def matrixComplexDef_80 : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → AuxNs1421 τ → AuxNs1421 τ' →
    (∀ z, matrixComplexDef_174 N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ aux_sym_728 τ M p q + b = aux_sym_728 τ' M p q + (N : ℂ) • aux_sym_8733 τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      AuxNs5772 (M * N) γ ∧ τ' = matrixComplexDef_3 γ τ

def matrixComplexDef_173 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 (M * N) γ → ∃ ε : aux_sym_10374 g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧
        ∀ τ, AuxNs1421 τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, matrixComplexDef_138 M (matrixComplexDef_3 γ τ) c = κ * ε c * matrixComplexDef_138 M τ c

def matrixComplexDef_154 : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M), 2 ≤ N → 0 < M →
    N ∣ M → AuxNs1421 τ → ∃ c', auxDef_3789 M N c c' ∧ matrixComplexDef_138 M τ c' ≠ 0

def auxDef_10832 : Prop :=
  auxDef_5155 → matrixComplexDef_154

end aux_sym_5167.aux_sym_6953
