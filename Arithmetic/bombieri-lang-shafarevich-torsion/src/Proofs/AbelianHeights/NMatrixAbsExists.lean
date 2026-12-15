import Proofs.CoreArithmetic.MatrixLinearNs2372AbsLtPred14
import Proofs.ArtinGalois.ComplexAnalyticNs108ArtinGaloisNs950

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.N
open Matrix Complex

def IsMatrixAbsExistsPred18 {g : ℕ} (τ : ArtinGaloisNs1088 g) : Prop := τ ∈ absDef_314 g ∧ (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 2 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

def zmodZmodDef (g : ℕ) : ℕ := 2 * ((g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1))

def IsAbelianHeightsExistsPred208 : Prop := ∀ g, (∀ τ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, IsMatrixAbsExistsPred18 (arithmeticAction γ.1 τ)) ∧ ∀ τ : ArtinGaloisNs1088 g, IsMatrixAbsExistsPred18 τ → CombinatoricsGraphNs10 (1 / zmodZmodDef g) τ

def coreArithmeticDef_406 (g n : ℕ) : ℕ := 4 * n ^ 2 * (6 * n ^ 2) ^ g + 2
def IsCoreArithmeticLePred268 (g n : ℕ) : ℕ := 4 * g * n ^ 2 + 4 * (g ^ 2 + 2) * ((2 * g + 3) * (8 * n ^ 4) * (2 * n ^ 2 * (6 * n ^ 2) ^ g)) + 2
def abelianHeightsDef_840 (g : ℕ) : ℕ := 2 * IsCoreArithmeticLePred268 g (zmodZmodDef g) * (2 * coreArithmeticDef_406 g (zmodZmodDef g))
def abelianHeightsDef_404 (g : ℕ) : ℕ := 2 * (4 * g + 3) * zmodZmodDef g ^ 2 + 1
def IsSumLePred16 (g : ℕ) : ℕ := ((2 * abelianHeightsDef_404 g) ^ (2 * g) + 1) * ((g + 1) * ((g + 1) * (2 * abelianHeightsDef_404 g) ^ 2) ^ g) + 16
def matrix_linear_exists_lem_1164 (g : ℕ) : ℕ := 2 * abelianHeightsDef_404 g * (IsSumLePred16 g).factorial
def abelianHeightsDef_42 (g n : ℕ) : ℕ := abelianHeightsDef_840 g * matrix_linear_exists_lem_1164 g * coreArithmeticDef_406 g n
def matrix_linear_exists_lem_22 (g n : ℕ) : ℕ := (6 * n ^ 2) ^ (g * 4 ^ g) + 32 * n

def IsExpNormSumExistsPred (g M n : ℕ) : Prop := ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 (1 / n) τ → (∃ i, 1 / (matrix_linear_exists_lem_22 g n : ℝ) ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖) ∧
  (∀ i, ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ matrix_linear_exists_lem_22 g n) ∧
  ∀ T ∈ IsCoreArithmeticIffPred24 g M, ‖∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ ≤ matrix_linear_exists_lem_22 g n * Real.exp (-(1 / (matrix_linear_exists_lem_22 g n : ℝ) * ∑ i, (τ i i).im))

def IsAbelianHeightsLtPred34 : Prop := ∀ g n M, 0 < n → 0 < M → abelianHeightsDef_42 g n ∣ M → 4 ∣ M ∧ Base g M (1 / n) (IsCoreArithmeticIffPred24 g M) ∧ IsExpNormSumExistsPred g M n

def IsAbelianHeightsExistsPred278 : Prop := ∀ g L, 0 < L → abelianHeightsDef_840 g ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ absDef_314 g, ∃ τ' ∈ absDef_314 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : artinGaloisDef_1040 g → ℤ, σ (mvpolyPolyDef_720 τ fun i => (y i : ℚ) / L) =
      κ * mvpolyPolyDef_720 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : AbelianHeightsNs14 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

def IsLogHeightDiscrFinrankNeZeroPred (core_arithmetic_eq_of_matrix_lem_476 : ℕ → ℕ) (A : ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop := ∀ g, 0 < core_arithmetic_eq_of_matrix_lem_476 g ∧ ∀ M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M →
  ∀ (τ : ArtinGaloisNs1088 g) (k : MatrixLinearNs1854.AlgClosureLoc10) [NumberField k] (c₀ : MatrixLinearNs1568 g M) (y : MatrixLinearNs1568 g M → k),
    MatrixLinearNs1854.ArtinGaloisNs846 M k τ → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c) →
    Height.logHeight y ≤ A g M * (Module.finrank ℚ k : ℝ) ^ B g * (1 + Real.log |(NumberField.discr k : ℝ)|)

def IsMvpolyPolyExistsPred60 (core_arithmetic_eq_of_matrix_lem_476 : ℕ → ℕ) (rel : ℕ → ℕ → ℕ) : Prop := ∀ g, 0 < core_arithmetic_eq_of_matrix_lem_476 g ∧ ∀ M, 0 < M → core_arithmetic_eq_of_matrix_lem_476 g ∣ M →
  (∀ f : Option (Option (MatrixLinearNs1428.complexAnalyticDef_106 g)) → MatrixLinearNs1568 g M, ∃ R : MvPolynomial (Option (Option (MatrixLinearNs1428.complexAnalyticDef_106 g))) ℤ, R ≠ 0 ∧
    CurveReduction.MatrixLinearNs1270 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ absDef_314 g, MvPolynomial.aeval (fun o => s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (f o)) R = 0) ∧
  ∀ (E : Fin g → MatrixLinearNs1568 g M) (f : Option (MatrixLinearNs1428.complexAnalyticDef_106 g) → MatrixLinearNs1568 g M), ∃ R : MvPolynomial (Option (Option (MatrixLinearNs1428.complexAnalyticDef_106 g))) ℤ, R ≠ 0 ∧
    CurveReduction.MatrixLinearNs1270 R (rel g M) (2 ^ rel g M) ∧ ∀ s : ℂ, ∀ τ ∈ absDef_314 g, MvPolynomial.aeval (fun o : Option (Option (MatrixLinearNs1428.complexAnalyticDef_106 g)) =>
      o.elim (s ^ (g + 2) * (Matrix.of fun i j => MatrixLinearNs1428.sumDef_598 τ (fun a => ((E i a : ℕ) : ℂ) / M) j).det)
        fun i => s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (f i)) R = 0

theorem abelian_heights_lt_lem_88 (g : ℕ) : 0 < zmodZmodDef g := by unfold zmodZmodDef; positivity

theorem abelian_heights_lt_lem_144 (g : ℕ) : 0 < abelianHeightsDef_840 g := by unfold abelianHeightsDef_840 IsCoreArithmeticLePred268 coreArithmeticDef_406; positivity

theorem abelian_heights_lt_lem_134 (g n : ℕ) : 0 < abelianHeightsDef_42 g n := by
  have := abelian_heights_lt_lem_144 g
  unfold abelianHeightsDef_42 matrix_linear_exists_lem_1164 abelianHeightsDef_404 coreArithmeticDef_406; positivity

end MatrixLinearNs2372.N
