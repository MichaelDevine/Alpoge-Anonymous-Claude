module
public import Proofs.PolynomialRings.AbelianHeightsMatrix34
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

def matrixDef_220 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  matrixDef_34 M (matrixSumMatrixDef_22 τ w.1) w.2.1 w.2.2.1 w.2.2.2

def MvpolyPolyIdealStruct66 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : PolynomialRingsNs2284 ι d), 𝒢.IsPresentation P h ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem p) 𝒢.matrix_linear_eq_lem_10600 ≠ 0

def IsMatrixDerivInjExistsPred : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : matrixDef_580 g → ℂ, ‖t‖ < ε → Siegel (matrixSumMatrixDef_22 τ t)) ∧
      ContDiffOn ℂ 1 (matrixDef_220 M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (matrixDef_220 M τ) (0, z₀, 1, 1))

def IsMatrixExistsPred174 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (matrixDef_232 M τ z₀),
          zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∩ O ⊆ matrixDef_220 M τ '' U

def IsPolynomialRingsEqPred174 : Prop :=
  IsMatrixExistsPred60 → IsMatrixExistsPred8 → IsMatrixNormExistsPred8 → IsMatrixDerivInjExistsPred

def IsPolynomialRingsEqPred936 : Prop :=
  IsMatrixExistsPred114 → IsPrimeLtPred4 → IsMatrixDerivInjExistsPred → IsMatrixExistsPred174 →
    MvpolyPolyIdealStruct66 → IsMvpolyPolyMatrixExistsPred38

end Arithmetic2.AbelianHeights
