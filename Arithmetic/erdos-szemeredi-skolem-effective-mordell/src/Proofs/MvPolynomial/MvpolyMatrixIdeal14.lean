module
public import Proofs.MvPolynomial.MvpolyPolyMatrix35
public import Proofs.MvPolynomial.MvpolyMatrixDet64

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g : ℕ}

def matrixComplexDef_41 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ :=
  aux_sym_534 M (matrixComplexSumDef_16 τ w.1) w.2.1 w.2.2.1 w.2.2.2

def mvpolyIdealComplexDef_30 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : AuxNs6719 ι d), 𝒢.aux_decl_163 P h ∧ eval (𝒢.aux_sym_313 p) 𝒢.aux_sym_8326 ≠ 0

def matrixComplexDerivDef_10 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : auxDef_8359 g → ℂ, ‖t‖ < ε → AuxNs1421 (matrixComplexSumDef_16 τ t)) ∧
      ContDiffOn ℂ 1 (matrixComplexDef_41 M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (matrixComplexDef_41 M τ) (0, z₀, 1, 1))

def matrixComplexNhdsDef_6 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
      (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (matrixComplexDef_45 M τ z₀),
          zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∩ O ⊆ matrixComplexDef_41 M τ '' U

def auxDef_1903 : Prop :=
  matrixComplexDef_60 → matrixComplexOptionDef → matrixComplexDistDef_5 → matrixComplexDerivDef_10

def auxDef_8033 : Prop :=
  matrixComplexFinsetDef → auxDef_6691 → matrixComplexDerivDef_10 → matrixComplexNhdsDef_6 →
    mvpolyIdealComplexDef_30 → mvpolyMatrixComplexDef_9

end aux_sym_5167.aux_sym_6953
