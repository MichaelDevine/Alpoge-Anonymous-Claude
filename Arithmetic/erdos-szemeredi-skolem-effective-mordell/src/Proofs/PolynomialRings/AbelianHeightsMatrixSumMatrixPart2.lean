module
public import Proofs.MatrixLinear.AbelianHeightsMatrixAbs
public import Proofs.PolynomialRings.AbelianHeightsCombinatoricsGraphNs252
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def matrixSumMatrixDef_32 (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def matrixDef_196 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ :=
  Sum.elim (matrixDef_668 M τ) (matrixDetMatrixDef_8 M τ)

def polynomialRingsDef_156 (g M : ℕ) : CoreArithmeticNs3768 g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => abelianHeightsDef_282 g)

def IsMatrixDetIntegralExistsPred : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def IsMatrixSumIntegralEqPred : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ α β : Fin g → ℝ,
    matrixSumMatrixDef_32 τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def IsMatrixDetExistsPred56 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, matrixSumMatrixDef_32 (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * matrixSumMatrixDef_32 τ β (-α)

def IsMatrixEqPred30 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, matrixSumMatrixDef_32 (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        matrixSumMatrixDef_32 τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def IsMatrixDetEqPred4 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      matrixSumMatrixDef_32 (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        matrixSumMatrixDef_32 τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def IsMatrixEqPred50 : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      matrixSumMatrixDef_32 τ (α + fun j => (k j : ℝ)) β = matrixSumMatrixDef_32 τ α β ∧
        matrixSumMatrixDef_32 τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * matrixSumMatrixDef_32 τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), matrixSumMatrixDef_32 τ (-α) (-β) = matrixSumMatrixDef_32 τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M),
      matrixDef_668 M τ c =
        matrixSumMatrixDef_32 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def IsMatrixDetAbsExistsPred : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def IsMatrixDetNormExistsPred6 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
          ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c)

def IsMatrixDetNormExistsPred10 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
          (∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c)) ∧
          ∀ f : Frame g M, matrixDetMatrixDef_8 M (matrixMatrixDef_50 γ τ) f =
            h ^ abelianHeightsDef_282 g * (∏ s, ζ (f s)) * matrixDetMatrixDef_8 M τ (fun s => σ (f s))

def IsMatrixDetExistsPred28 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        Siegel (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : CoreArithmeticNs3768 g M,
          matrixDef_668 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * matrixDef_668 M τ c

def IsMatrixDetExistsPred72 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        Siegel (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : CoreArithmeticNs3768 g M,
            matrixDef_668 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * matrixDef_668 M τ c) ∧
          ∀ f : Frame g M, matrixDetMatrixDef_8 M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ f

def IsMvpolyPolyEqZeroPred6 : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
    (∀ τ, Siegel τ → aeval (matrixDef_196 M τ) G = 0) →
      ∀ m τ, Siegel τ →
        aeval (matrixDef_196 M τ) (weightedHomogeneousComponent (polynomialRingsDef_156 g M) m G) = 0

def IsMatrixExistsPred26 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ c : CoreArithmeticNs3768 g M, matrixDef_668 M τ c ≠ 0

def IsMatrixNormExistsPred12 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ f : Frame g M,
      ∃ c : CoreArithmeticNs3768 g M, ‖matrixDetMatrixDef_8 M τ f‖ ≤ K * ‖matrixDef_668 M τ c‖ ^ abelianHeightsDef_282 g

def IsPolynomialRingsEqPred54 : Prop := IsMatrixDetIntegralExistsPred → IsMatrixSumIntegralEqPred → IsMatrixDetExistsPred56

def IsPolynomialRingsEqPred718 : Prop :=
  IsMatrixDetExistsPred56 → IsMatrixEqPred30 → IsMatrixDetEqPred4 → IsMatrixEqPred50 →
    IsMatrixDetAbsExistsPred → IsMatrixDetMemPred8 → IsMatrixDetNormExistsPred6

def IsPolynomialRingsEqPred410 : Prop :=
  IsMatrixDetNormExistsPred6 → IsMvpolyPolyDiffOnMemPred → IsMatrixMemPred12 → IsMatrixDetMemPred8 →
    IsMatrixExistsPred26 → IsMatrixDetNormExistsPred10

def IsPolynomialRingsEqPred544 : Prop :=
  IsMatrixDetExistsPred56 → IsMatrixEqPred30 → IsMatrixEqPred50 → IsMatrixDetExistsPred28

def IsPolynomialRingsEqPred1514 : Prop :=
  IsMatrixDetExistsPred28 → IsMvpolyPolyDiffOnMemPred → IsMatrixMemPred12 → IsMatrixExistsPred26 →
    IsMatrixDetExistsPred72

def IsPolynomialRingsEqPred244 : Prop := IsMatrixDetExistsPred72 → IsMvpolyPolyEqZeroPred6

def IsPolynomialRingsEqPred246 : Prop :=
  IsMatrixDetNormExistsPred10 → IsMatrixDetMemPred8 → IsMatrixExistsPred182 → IsMvpolyPolyMatrixExistsPred36 →
    IsMatrixMemPred12 → IsMatrixNormExistsPred12

end Arithmetic2.AbelianHeights
