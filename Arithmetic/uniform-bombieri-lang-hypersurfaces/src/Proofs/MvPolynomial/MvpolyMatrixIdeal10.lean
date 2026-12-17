module
public import Proofs.NumberField.NumberFieldMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial

variable {g : ℕ}

def matrixComplexDef_27 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def matrixComplexDef_3 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (matrixComplexDef_27 γ τ)⁻¹

def AuxNs5772 {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def matrixComplexDef_166 (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ matrixComplexDef_138 M τ' = κ • matrixComplexDef_138 M τ

def matrixDef_304 (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, AuxNs1421 σ → matrixComplexDef_166 M σ (matrixComplexDef_3 γ σ)

variable (g) in
def mvpolyMatrixAlgHomDef_2 (M : ℕ) :
    MvPolynomial (aux_sym_10374 g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // AuxNs1421 τ} → ℂ) :=
  aeval fun c p => p.1 * matrixComplexDef_138 M p.2.1 c

variable (g) in
def idealDef_48 (M : ℕ) : Ideal (MvPolynomial (aux_sym_10374 g M) ℂ) :=
  RingHom.ker (mvpolyMatrixAlgHomDef_2 g M)

variable (g) in
abbrev mvpolyComplexDef_4 (M : ℕ) := MvPolynomial (aux_sym_10374 g M) ℂ ⧸ idealDef_48 g M

def auxDef_13430 (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    aux_sym_10374 g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def auxDef_12464
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def mvpolyComplexProdDef (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (aux_sym_10374 g M) ℂ :=
  ∏ v, X (auxDef_13430 M (s v))

end aux_sym_5167.aux_sym_6953

