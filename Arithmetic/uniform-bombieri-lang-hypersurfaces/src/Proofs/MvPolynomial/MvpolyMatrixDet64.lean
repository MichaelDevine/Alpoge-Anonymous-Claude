module
public import Proofs.MvPolynomial.MvpolyPolyMatrix15

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

def matrixComplexDef_107 : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ F : (Fin g → ℂ) → ℂ, matrixComplexDerivDef_6 (a + b) τ F → F ∈ aux_decl_924 a b τ

def complexFinsetEvalDef_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_29 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧ eval x (mvpolyComplexFinsetDef_19 T) ≠ 0) →
        x ∈ matrixComplexDef_108 g M

def matrixComplexFinsetDef : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧ eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T) ≠ 0

def matrixComplexDef_60 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0

def matrixDetComplexDef_61 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      IsUnit (matrixComplexDef_19 γ τ).det ∧ AuxNs1421 (matrixComplexDef_22 γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          matrixComplexDef_22 (γ' * γ) τ = matrixComplexDef_22 γ' (matrixComplexDef_22 γ τ)

def matrixDetSumDef_9 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def matrixDetComplexDef_24 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((matrixComplexDef_22 γ' τ).map Complex.im).det ≤ ((matrixComplexDef_22 γ τ).map Complex.im).det

def matrixComplexDef_142 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, matrixComplexSumDef_13 c (matrixComplexDef_22 γ τ)

def auxDef_6685 : Prop :=
  matrixDetComplexDef_61 → matrixDetSumDef_9 → matrixDetComplexDef_24 → matrixComplexDef_142

def matrixComplexDef_158 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → AuxNs1421 τ →
    ∀ u : Fin g → ℤ, matrixComplexDerivDef_6 a τ (matrixComplexExpDef_11 a τ u)

def matrixSubmoduleComplexDef_6 : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → AuxNs1421 τ →
    ∀ f : (Fin g → ℂ) → ℂ, matrixComplexDerivDef_6 a τ f → f ∈ Submodule.span ℂ (Set.range (matrixComplexExpDef_11 a τ))

def matrixComplexSumDef_20 : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → AuxNs1421 τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      matrixComplexExpDef_11 a τ u z * matrixComplexExpDef_11 b τ v z =
        ∑' d : Fin g → ℤ, matrixComplexExpDef_9 a b τ u v d * matrixComplexExpDef_11 (a + b) τ (u + v + (a : ℤ) • d) z

def matrixComplexExpDef_16 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    matrixComplexSumDef_13 c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def matrixComplexDef_200 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      ∀ F : (Fin g → ℂ) → ℂ, matrixComplexDerivDef_6 (a + b) τ F → F ∈ aux_decl_924 a b τ

def auxDef_6869 : Prop :=
  matrixComplexDef_158 → matrixSubmoduleComplexDef_6 → matrixComplexSumDef_20 → matrixComplexExpDef_16 → matrixComplexDef_200

def matrixDetComplexDef_49 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          matrixComplexDerivDef_6 a (matrixComplexDef_22 γ τ) f ↔
            matrixComplexDerivDef_6 a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def auxDef_3962 : Prop :=
  matrixDetComplexDef_61 → matrixComplexDef_142 → matrixComplexDef_200 → matrixDetComplexDef_49 →
    matrixComplexDef_107

end aux_sym_5167.aux_sym_6953
