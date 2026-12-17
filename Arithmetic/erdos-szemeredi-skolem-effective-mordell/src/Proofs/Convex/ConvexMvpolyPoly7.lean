module
public import Proofs.NumberField.NumberFieldMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def matrixComplexDef_18 (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def aux_sym_7467 {M : ℕ} (c : aux_sym_10374 g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def mvpolyMatrixComplexDef_17 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) (n : Fin g → ℤ) : ℂ :=
  eval (aux_sym_7467 c n) P * exp (Real.pi * I * (aux_sym_7467 c n ⬝ᵥ τ *ᵥ aux_sym_7467 c n) +
    2 * Real.pi * I * (aux_sym_7467 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def mvpolyMatrixComplexDef_55 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) : ℂ :=
  ∑' n : Fin g → ℤ, mvpolyMatrixComplexDef_17 M P τ c n

def complexDef_536 (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def matrixComplexDerivDef_11 (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ matrixComplexDef_18 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def mvpolyMatrixComplexDef_25 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ matrixComplexDef_18 g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : aux_sym_10374 g M) (n : Fin g → ℤ), ‖mvpolyMatrixComplexDef_17 M P τ c n‖ ≤ b n

def mvpolyMatrixComplexDef_2 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : aux_sym_10374 g M),
    matrixComplexDerivDef_11 (fun τ => mvpolyMatrixComplexDef_55 M P τ c) ∧
    ContinuousOn (fun τ => mvpolyMatrixComplexDef_55 M P τ c) (matrixComplexDef_18 g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => mvpolyMatrixComplexDef_55 M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ matrixComplexDef_18 g} ∧
    ∀ τ ∈ matrixComplexDef_18 g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => mvpolyMatrixComplexDef_55 M P (τ + t • D) c)
        (mvpolyMatrixComplexDef_55 M (P * complexDef_536 D) τ c) 0

def matrixComplexDef_187 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M),
    matrixComplexDef_138 M τ c = mvpolyMatrixComplexDef_55 M 1 τ c ∧
      (τ ∈ matrixComplexDef_18 g → ∀ p : auxDef_8359 g,
        matrixComplexDerivDef_16 M τ c p = mvpolyMatrixComplexDef_55 M (X p.1.1 * X p.1.2) τ c)

def mvpolyMatrixComplexDef_56 : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g)) →
    ∀ P : MvPolynomial σ ℂ, matrixComplexDerivDef_11 (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (matrixComplexDef_18 g)

def continuousDef_22 : Prop :=
  ∀ g M : ℕ, (∀ c : aux_sym_10374 g M, matrixComplexDerivDef_11 (fun τ => matrixComplexDef_138 M τ c) ∧
      ContinuousOn (fun τ => matrixComplexDef_138 M τ c) (matrixComplexDef_18 g)) ∧
    ∀ f : Frame g M, matrixComplexDerivDef_11 (fun τ => auxDef_8630 M τ f) ∧
      ContinuousOn (fun τ => auxDef_8630 M τ f) (matrixComplexDef_18 g)

def matrixComplexEventuallyDef : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), matrixComplexDerivDef_11 F →
    ∀ τ₀, AuxNs1421 τ₀ → (∀ᶠ τ in 𝓝[{τ | AuxNs1421 τ}] τ₀, F τ = 0) → ∀ τ, AuxNs1421 τ → F τ = 0

def convexMatrixComplexDef : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), matrixComplexDerivDef_11 F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ AuxNs1421 τ ∧ F τ ≠ 0}

def mvpolyPolyMatrixDef_6 : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, matrixComplexDerivDef_11 (F s) ∧ ContinuousOn (F s) (matrixComplexDef_18 g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, AuxNs1421 τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, AuxNs1421 τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | AuxNs1421 τ} ∧
        ∀ τ, AuxNs1421 τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def auxDef_5025 : Prop := mvpolyMatrixComplexDef_25 → mvpolyMatrixComplexDef_2

def auxDef_9488 : Prop := mvpolyMatrixComplexDef_2 → matrixComplexDef_187

def auxDef_3872 : Prop :=
  mvpolyMatrixComplexDef_2 → matrixComplexDef_187 → mvpolyMatrixComplexDef_56 → continuousDef_22

def auxDef_4975 : Prop :=
  mvpolyMatrixComplexDef_56 → matrixComplexEventuallyDef → convexMatrixComplexDef →
    mvpolyPolyMatrixDef_6

end aux_sym_5167.aux_sym_6953
