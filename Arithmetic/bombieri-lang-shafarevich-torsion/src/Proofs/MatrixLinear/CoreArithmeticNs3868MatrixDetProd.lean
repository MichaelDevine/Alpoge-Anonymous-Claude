module
public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart4
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix266
public import Proofs.PolynomialRings.CoreArithmeticNs3868MatrixEqPred14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def IsMatrixDetProdExistsPred (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, matrixMatrixDef_266 Y U i i ≤ C g * Y.det

def matrixLinearDef_464 (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def IsMatrixLinearEqPred392 : Prop :=
  IsMatrixDetProdExistsPred matrixLinearDef_464

def IsMatrixDetExistsPred24 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def matrixLinearDef_1024 (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def IsMatrixLinearEqPred776 : Prop :=
  ∀ C : ℕ → ℝ, IsMatrixDetProdExistsPred C → IsMatrixDetExistsPred24 (matrixLinearDef_1024 C)

def IsMatrixLinearEqPred580 : Prop :=
  ∀ c : ℕ → ℝ, IsMatrixDetMemPred8 → IsMatrixDetExistsPred24 c → IsMatrixDetExistsPred20 →
    IsPolynomialRingsLtPred88 fun g => min (c g) (1 / 2)

def expSumDef_6 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def expCardDef (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (matrixDef_580 g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      expSumDef_6 g c) + 1⌋₊ + 1

def IsMatrixExistsPred250 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0

def IsMatrixLinearEqPred1088 : Prop :=
  IsMatrixExistsPred250 expCardDef

def IsMatrixExistsPred254 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0

def IsMatrixLinearEqPred1752 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), IsMatrixDetMemPred8 → IsPolynomialRingsLtPred88 c →
    IsMatrixExistsPred250 M₁ → IsMatrixExistsPred154 →
      IsMatrixExistsPred254 fun g => 2 * max (M₁ g (c g)) 1

def expSumDef_8 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def matrixLinearDef_234 (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * expSumDef_8 g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def IsMatrixExpNormExistsPred8 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      (∃ c' : CoreArithmeticNs3768 g M, δ ≤ ‖matrixDef_668 M τ c'‖) ∧
      (∀ c' : CoreArithmeticNs3768 g M, ‖matrixDef_668 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
        ‖eval (matrixDef_484 M τ) (mvpolyPolyProdDef_52 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def IsMatrixLinearEqPred310 : Prop :=
  IsMatrixExpNormExistsPred8 matrixLinearDef_234

def IsMatrixLinearExistsPred142 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (IsMvpolyPolyIdealExistsPred106 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧ eval x (mvpolyPolyProdDef_52 T) ≠ 0) →
        x ∈ IsMvpolyPolyIdealExistsPred106 g M

def IsMatrixLinearEqPred60 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), IsMatrixDetMemPred8 → IsPolynomialRingsLtPred88 c →
    IsMatrixDetExistsPred50 → IsMatrixNormExistsPred6 → IsMatrixExpNormExistsPred8 M₁ →
      IsMatrixLinearExistsPred142 fun g => 2 * max (M₁ g (c g)) 1

def IsMatrixLinearExistsPred302 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_102 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧ eval x (mvpolyPolyProdDef_52 T) ≠ 0) →
        x ∈ IsMvpolyPolyIdealExistsPred106 g M

def IsMatrixLinearEqPred1094 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, IsPrimeEqPred22 → IsMvpolyPolyExistsPred196 → IsMatrixExistsPred254 L₁ →
    IsMatrixNormExistsPred6 → IsMatrixLinearExistsPred142 L₂ → MvpolyPolyIdealStruct32 →
      MvpolyPolyIdealStruct138 → IsMvpolyPolyIrredNeZeroPred → MvpolyPolyIdealStruct150 →
        IsMatrixLinearExistsPred302 fun g => L₁ g * L₂ g

def IsMatrixLinearExistsPred390 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (IsMvpolyPolyIdealExistsPred112 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred112 g M

def IsMatrixLinearEqPred1674 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), IsMatrixDetMemPred8 → IsPolynomialRingsLtPred88 c →
    IsMatrixDetExistsPred46 → IsMatrixNormExistsPred6 → IsMatrixNormExistsPred4 → IsMatrixExpNormExistsPred8 M₁ →
      IsMatrixLinearExistsPred390 fun g => 2 * (M₁ g (c g) + 1)

def IsMatrixLinearExistsPred38 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_92 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred112 g M

def IsMatrixLinearEqPred1466 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, IsPrimeEqPred108 → IsMvpolyPolyExistsPred282 →
    IsMatrixExistsPred254 L₁ → IsMatrixNormExistsPred6 → IsMatrixNormExistsPred4 →
      IsMatrixLinearExistsPred390 L₂ → MvpolyPolyIdealStruct32 → MvpolyPolyIdealStruct138 →
        IsMvpolyPolyIrredNeZeroPred → MvpolyPolyIdealStruct150 → IsMatrixLinearExistsPred38 fun g => L₁ g * L₂ g

def IsMvpolyPolyExistsPred128 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
      (∃ τ, Siegel τ ∧ eval (matrixDef_196 M τ) h ≠ 0) ∧
      ∀ x : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
          (∀ τ, Siegel τ → eval (matrixDef_196 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, Siegel τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * matrixDef_668 M τ c)
            (fun f => s ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ f)

def IsMatrixLinearEqPred1314 : Prop :=
  ∀ L : ℕ → ℕ, IsMatrixLinearExistsPred38 L → IsMatrixExistsPred114 →
    IsMvpolyPolyExistsPred128 fun g => 4 * L g

def IsMatrixExpAbsNeZeroPred (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    IsMatrixAbsSumLePred c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def matrixLinearDef_1340 (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def IsMatrixLinearEqPred1152 : Prop :=
  IsMatrixExpAbsNeZeroPred matrixLinearDef_1340

def IsMatrixLePred30 (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsMatrixAbsSumLePred c τ →
      ∀ F : (Fin g → ℂ) → ℂ, IsDiffSubmoduleMatrixEqPred (a + b) τ F → F ∈ IsSubmoduleMatrixAbsExistsPred6 a b τ

def IsMatrixLinearEqPred342 : Prop :=
  ∀ K : ℕ → ℝ → ℝ, IsMatrixLtPred38 → IsSubmoduleMatrixLtPred → IsMatrixSumLtPred4 →
    IsMatrixExpAbsNeZeroPred K → IsMatrixLePred30 fun g c => ⌈2 * K g c⌉₊ + 1

def IsMatrixLePred16 (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ F : (Fin g → ℂ) → ℂ, IsDiffSubmoduleMatrixEqPred (a + b) τ F → F ∈ IsSubmoduleMatrixAbsExistsPred6 a b τ

def IsMatrixLinearEqPred970 : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), IsMatrixDetMemPred8 → IsPolynomialRingsLtPred88 c →
    IsMatrixLePred30 N₀ → IsMatrixDetIffPred4 →
      IsMatrixLePred16 fun g => max (N₀ g (c g)) 1

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
