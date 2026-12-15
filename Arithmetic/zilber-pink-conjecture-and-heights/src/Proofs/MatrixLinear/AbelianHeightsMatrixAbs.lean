module
public import Proofs.AbelianHeights.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def matrixAbsDef (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def matrixSumDef_22 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def mvpolyPolyDef_486 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  eval (matrixSumDef_22 c n) P * exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n) +
    2 * Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def mvpolyPolyDef_1416 (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) : ℂ :=
  ∑' n : Fin g → ℤ, mvpolyPolyDef_486 M P τ c n

def matrixDef_804 (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def IsDiffMatrixMatrixMemPred (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ matrixAbsDef g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def IsMvpolyPolyMatrixExistsPred70 : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ matrixAbsDef g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ), ‖mvpolyPolyDef_486 M P τ c n‖ ≤ b n

def IsMvpolyPolyDiffOnMemPred : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : CoreArithmeticNs3768 g M),
    IsDiffMatrixMatrixMemPred (fun τ => mvpolyPolyDef_1416 M P τ c) ∧
    ContinuousOn (fun τ => mvpolyPolyDef_1416 M P τ c) (matrixAbsDef g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => mvpolyPolyDef_1416 M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ matrixAbsDef g} ∧
    ∀ τ ∈ matrixAbsDef g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => mvpolyPolyDef_1416 M P (τ + t • D) c)
        (mvpolyPolyDef_1416 M (P * matrixDef_804 D) τ c) 0

def IsMatrixMemPred12 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M),
    matrixDef_668 M τ c = mvpolyPolyDef_1416 M 1 τ c ∧
      (τ ∈ matrixAbsDef g → ∀ p : matrixDef_580 g,
        matrixDef_464 M τ c p = mvpolyPolyDef_1416 M (X p.1.1 * X p.1.2) τ c)

def IsMvpolyPolyContEqPred2 : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g)) →
    ∀ P : MvPolynomial σ ℂ, IsDiffMatrixMatrixMemPred (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (matrixAbsDef g)

def IsContEqPred12 : Prop :=
  ∀ g M : ℕ, (∀ c : CoreArithmeticNs3768 g M, IsDiffMatrixMatrixMemPred (fun τ => matrixDef_668 M τ c) ∧
      ContinuousOn (fun τ => matrixDef_668 M τ c) (matrixAbsDef g)) ∧
    ∀ f : Frame g M, IsDiffMatrixMatrixMemPred (fun τ => matrixDetMatrixDef_8 M τ f) ∧
      ContinuousOn (fun τ => matrixDetMatrixDef_8 M τ f) (matrixAbsDef g)

def IsMatrixAbsEventuallyPred : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), IsDiffMatrixMatrixMemPred F →
    ∀ τ₀, Siegel τ₀ → (∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, F τ = 0) → ∀ τ, Siegel τ → F τ = 0

def IsConvexMatrixAbsNeZeroPred : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), IsDiffMatrixMatrixMemPred F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ Siegel τ ∧ F τ ≠ 0}

def IsMvpolyPolyContExistsPred : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, IsDiffMatrixMatrixMemPred (F s) ∧ ContinuousOn (F s) (matrixAbsDef g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, Siegel τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, Siegel τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧
        ∀ τ, Siegel τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def IsMatrixLinearEqPred654 : Prop := IsMvpolyPolyMatrixExistsPred70 → IsMvpolyPolyDiffOnMemPred

def IsMatrixLinearEqPred1318 : Prop := IsMvpolyPolyDiffOnMemPred → IsMatrixMemPred12

def IsMatrixLinearEqPred480 : Prop :=
  IsMvpolyPolyDiffOnMemPred → IsMatrixMemPred12 → IsMvpolyPolyContEqPred2 → IsContEqPred12

def IsMatrixLinearEqPred646 : Prop :=
  IsMvpolyPolyContEqPred2 → IsMatrixAbsEventuallyPred → IsConvexMatrixAbsNeZeroPred →
    IsMvpolyPolyContExistsPred

end Arithmetic2.AbelianHeights
