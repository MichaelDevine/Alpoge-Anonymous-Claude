import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.ComplexAnalytic.ZComplexAnalyticLt
import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.CoreArithmetic.CoreArithmeticNs1734CardExistsPred116

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex Metric
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open H (normSumProdDef matrix_linear_eq_lem_120 MatrixLinearNs2350)
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
def IsComplexAnalyticExistsPred50 : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → ∀ Q : CoreArithmeticNs1920 n ℝ, Q.PosDef → ∃ (P : matrixLinearDef_768 n) (χ : Fin n → ℝ), ConvexMeasureNs1494 (1 / A 1 R) ((matrixMatrixDef_80 P.1)ᵀ * Q * matrixMatrixDef_80 P.1) χ
def matrix_linear_exists_lem_1118 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] R, ContainsSpecialLinear R → Fintype.card κ ≤ R → ∀ (Q B P P' : Matrix κ κ ℝ) (Z : Matrix κ κ ℤ) χ (ν : ℝ),
  P * P' = 1 → matrixMatrixDef_80 Z = P' * B * P → ConvexMeasureNs1494 (1 / R) (Pᵀ * Q * P) χ → Q.det ≠ 0 → Bᵀ * Q = Q * B → 0 < ν → (B * B).trace ≤ ν →
    ∀ i j, |(Z i j : ℝ)| ≤ A 1 R * ν
def IsDiffOnDiffNormExistsPred12 : Prop := ∀ R (f : ℂ → ℂ) (s : ℝ), ContainsSpecialLinear R → DifferentiableOn ℂ f (ball 0 (1 + 1 / R)) → (∀ q ∈ ball (0 : ℂ) (1 + 1 / R), ‖f q‖ ≤ R * s) →
  s ≤ R * ‖f 1‖ → ∃ ν ≤ R ^ 3, s * ν.factorial ≤ R ^ 5 * ‖iteratedDeriv ν f 0‖
section
variable (D : PolynomialRingsNs280) (R b : ℕ)
def IsCoreArithmeticEqPred2670 : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y ∈ D.X | ‖y‖ ≤ b}
def mvpoly_poly_coeff_ne_zero_lem {E : Type} [Norm E] (y : E) : ℝ := (b * (1 + ‖y‖)) ^ b
def ArtinGaloisNs2100 (α : CoreArithmeticNs1920 D.n ℚ) : Prop := D.MatrixLinearNs62 D α ∧ MatrixLinearNs1734 b α
def IsComplexAnalyticMemPred6 : Prop := MatrixLinearNs1698 b (· ∈ matrix_linear_nonempty_lem_12 D.L) ∧ MatrixLinearNs1698 b (· ∈ D.X) ∧ MatrixLinearNs1698 b (CoreArithmeticNs1730 D) ∧ (MatrixLinearNs1698 b fun p : IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => D.SchemesCurvesNs116 p.1 p.2.1 p.2.2) ∧
  (MatrixLinearNs1698 b fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℂ => p.1 ∈ D.X ∧ p.2.1 ∈ D.X ∧ p.2.2 = D.co p.1 p.2.1) ∧
  (MatrixLinearNs1698 b fun p : CoreArithmeticNs1920 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℝ × ℂ => p.2.1 ∈ D.X ∧ p.2.2 = D.detDef_26 p.1 p.2.1) ∧ MatrixLinearNs1698 b fun p : IsPolynomialRingsEqPred490 D.n ℝ × ℝ => p.1 ∈ D.X ∧ p.2 = matrixMatrixDef_4 D p.1
def IsNcardAbsLePred20 : Prop := {z ∈ matrix_linear_nonempty_lem_12 D.L | N.mvpolyPolyDef_720 D z = N.mvpolyPolyDef_720 D D.y₀}.ncard ≤ b
def IsComplexAnalyticExistsPred56 : Prop := (∀ y ∈ D.X, ∃ P, D.PolynomialRingsNs6 P (1 / b) y) ∧ D.PolynomialRingsNs6 1 (1 / b) D.y₀ ∧
  (∀ P P' y, D.PolynomialRingsNs6 P (1 / R) y → D.PolynomialRingsNs6 P' (1 / R) y → MatrixLinearNs1282 b (P⁻¹ * P')) ∧ ∀ M, 0 < M → M ≤ R → ∃ f : matrixLinearDef_768 D.n → Fin b,
    ∀ P P' y y', D.PolynomialRingsNs6 P (1 / R) y → D.PolynomialRingsNs6 P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M
def IsNormAbsLePred8 : Prop := (∀ y ∈ D.X, ‖y‖ * matrixMatrixDef_4 D y ≤ b ∧ 1 ≤ mvpoly_poly_coeff_ne_zero_lem b y * matrixMatrixDef_4 D y ∧ ‖D.co D.y₀ y‖ ≤ b) ∧
  ∀ g, CoreArithmeticNs1730 D g → ∀ i j, |g i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ D.y₀‖)
def IsNormAbsEqZeroPred : Prop := (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ b * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x)) ∧ (∀ i j, |D.exp_norm_exists_lem_6 y i j| ≤ b * (1 + ‖y‖) ^ 2) ∧
  ∀ a, N.MatrixLinearNs34 D a → ∀ i j, |a i j| ≤ b * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧ ‖D.y₀‖ ≤ b ∧
    ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ b * ‖D.pm D.y₀ *ᵥ mvpoly_poly_eq_lem_10 x‖
def CoreArithmeticNs812 (c : ComplexAnalyticNs30 D) : Prop := IsArtinGaloisEqPred1018 ℂ b c.B ∧ (∀ v (ρ : ℝ), 1 ≤ ρ → ball v ρ⁻¹ ⊆ c.Ω → ‖c.pt v‖ ≤ (b * ρ) ^ b) ∧ ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧ (∀ v ∈ closedBall (c.cd y) (mvpoly_poly_coeff_ne_zero_lem b y)⁻¹, v ∈ c.Ω ∧
  ‖c.pt v - y‖ ≤ mvpoly_poly_coeff_ne_zero_lem b y * ‖v - c.cd y‖) ∧ ∀ x ∈ D.X, ‖c.cd x - c.cd y‖ ≤ mvpoly_poly_coeff_ne_zero_lem b y * ‖x - y‖
def IsComplexAnalyticExistsPred38 : Prop := (∃ c, CoreArithmeticNs812 D b c) ∧ ∀ c : ComplexAnalyticNs30 D, IsArtinGaloisEqPred1018 ℂ R c.B → CoreArithmeticNs812 D b c
def IsNormSumExistsPred4 : Prop := ∃ e ≤ b, ∃ u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ b ∧
  ∀ y ∈ D.X, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_4 D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def IsAnalyticNormMemPred2 : Prop := ∀ (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) z (r : ℝ), Set.MapsTo β (ball z r) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z r) → ∀ t ∈ ball z r, H.Eqv D ((r / (r - ‖t - z‖)) ^ b) (β z) (β t)
def IsPrimeCardExistsPred4 : Prop := ∃ 𝒮 : Finset (CoreArithmeticNs1920 D.n ℚ), 𝒮.card ≤ b ∧ (∀ P ∈ 𝒮, IsUnit P) ∧ ∀ (p N : ℕ) (a : CoreArithmeticNs1920 D.n (CoreArithmeticNs1734.PolynomialRingsNs402 p)), p.Prime →
  Lie.MatrixLinearNs34 D.L a → CoreArithmeticNs1734.CoreArithmeticNs2324 N a → ∃ P ∈ 𝒮, ∃ d α, CoreArithmeticNs3762.ArtinGaloisNs3002 D D d α ∧ CoreArithmeticNs1734.CoreArithmeticNs2324 1 (a⁻¹ * CoreArithmeticNs1734.matrix_linear_prop_lem_860 p (α * P))
def IsComplexAnalyticExistsPred : Prop := ∃ z ∈ IsCoreArithmeticEqPred2670 D b, IsArtinGaloisEqPred1018 ℝ b z ∧ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 z) = ⊥
def IsNormExistsPred44 : Prop := ∃ a ≤ b, 0 < a ∧ ∀ x ∈ IsCoreArithmeticEqPred2670 D R, ∀ Q : ℕ, 0 < Q → ∀ y ∈ D.X, ‖y - x‖ ≤ 1 / a →
  ∃ α, ArtinGaloisNs2100 D ((b * Q) ^ b) α ∧ ‖y - matrix_linear_eq_lem_120 D α x‖ ≤ 1 / Q
variable {D}
structure LinearRecurrenceNs138 (a : D.MatrixLinearNs1498) : Prop where
  N : ∀ j i, |a.N j i| ≤ b
  K : ∃ ρ ≤ b, a.K = IsCoreArithmeticEqPred2670 D ρ
  matrixLinearDef_1292 : ∃ π : Fin 5 → CoreArithmeticNs1920 D.n ℚ, (∀ i, MatrixLinearNs1734 b (π i)) ∧ (∀ j, π 4 *ᵥ submoduleDef_248 (a.N j) = submoduleDef_248 (a.N j)) ∧ ∑ i, π i = 1 ∧
    (∀ i j, π i * π j = if i = j then π i else 0) ∧ ∀ s : ℚ, 0 < s → D.MatrixLinearNs62 D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i)
structure ArtinGaloisNs2926 (a : D.MatrixLinearNs1498) : Prop where
  tr : ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -(1 / b : ℝ) ≤ (z j).im) → ∃ y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y ∧ ‖y‖ ≤ mvpoly_poly_coeff_ne_zero_lem b z ∧
    ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ≤ mvpoly_poly_coeff_ne_zero_lem b z ∧ 1 ≤ mvpoly_poly_coeff_ne_zero_lem b z * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖
  ht : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧ ‖t‖ ≤ b * (1 + ‖y‖)
  sys : ∀ y ∈ D.X, ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set → ‖arithmeticAction γ y‖ ≤ b * (1 + ‖y‖)
  matrix_linear_eq_lem_3254 : ∃ α, ArtinGaloisNs2100 D b α ∧ ∀ y ∈ a.set, ‖matrix_linear_eq_lem_120 D α y‖ ≤ b + ‖y‖ / R
  sh : ∀ ν : Fin a.m → ℚ, (∀ j, PolynomialRingsNs410 R (ν j)) → ∃ α, ArtinGaloisNs2100 D b α ∧ ∀ z x y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y → D.SchemesCurvesNs116 (a.sumDef_266 fun j => z j + ν j) x (matrix_linear_eq_lem_120 D α y)
variable (D)
def IsComplexAnalyticExistsPred30 : Prop := ∀ y, ConvexMeasureNs1340 D R y → ∃ a : D.MatrixLinearNs1498, LinearRecurrenceNs138 b a ∧ y ∈ a.set
def IsNormLePred40 : Prop := ∀ y, ConvexMeasureNs1340 D R y → ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → ‖y‖ ≤ b * (1 + ‖arithmeticAction γ y‖)
def IsComplexAnalyticExistsPred58 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ a : D.MatrixLinearNs1498, LinearRecurrenceNs138 b a ∧ arithmeticAction γ y ∈ a.set
def IsComplexAnalyticEqPred214 : Prop := ∀ a : D.MatrixLinearNs1498, LinearRecurrenceNs138 R a → ArtinGaloisNs2926 R b a
def IsNormLePred20 : Prop := ∀ k f (s : ℝ), D.ArtinGaloisNs1316 3 k f → (∀ y ∈ IsCoreArithmeticEqPred2670 D b, ‖f y‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * mvpoly_poly_coeff_ne_zero_lem b y ^ (k + 1)
def IsNormLePred26 : Prop := ∀ k ≤ R, ∀ f (s : ℝ), D.ArtinGaloisNs1316 3 k f → ∀ x ∈ IsCoreArithmeticEqPred2670 D R,
  (∀ α, ArtinGaloisNs2100 D b α → ‖matrix_linear_eq_lem_120 D α x - x‖ ≤ 1 / R → ‖f (matrix_linear_eq_lem_120 D α x)‖ ≤ s) → ∀ y ∈ D.X, ‖f y‖ ≤ s * mvpoly_poly_coeff_ne_zero_lem b y
def IsExpNormExistsPred2 : Prop := ∀ k ≤ R, ∀ f (s : ℝ) (a : D.MatrixLinearNs1498), LinearRecurrenceNs138 R a → D.ArtinGaloisNs1316 3 k f → (∀ y ∈ D.X, ‖f y‖ ≤ s * mvpoly_poly_coeff_ne_zero_lem R y) → ∀ x ∈ a.K, s ≤ R * ‖f x‖ →
  ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y →
    ∃ α, ArtinGaloisNs2100 D b α ∧ s * Real.exp (-(b * (1 + ‖y‖))) ≤ ‖f (matrix_linear_eq_lem_120 D α y)‖
variable {D} (C : D.LinearRecurrenceNs6)
abbrev core_arithmetic_exists_lem_920 : IsPolynomialRingsEqPred490 D.n ℝ → ℝ := normSumProdDef D (C.θ 3) (C.𝒯 3)
def IsMvpolyPolyNormLePred2 : Prop := ∀ j ≤ R, ∀ (P : MvPolynomial (Fin (C.r 3)) ℂ) (s : ℝ), P.IsHomogeneous j →
  (∀ y ∈ IsCoreArithmeticEqPred2670 D b, ‖P.eval (C.θ 3 y)‖ ≤ s) → ∀ x ∈ IsCoreArithmeticEqPred2670 D R, ∀ y ∈ D.X, ‖P.eval (C.θ 3 y)‖ * ‖C.θ 3 x‖ ^ j ≤ b * s * ‖C.θ 3 y‖ ^ j
def IsNormLePred46 : Prop := ∀ α, ArtinGaloisNs2100 D R α → ∀ k ≤ R, MatrixLinearNs826.ComplexAnalyticNs18 3 k (C.θ 3) → ∀ y ∈ D.X,
  ‖C.θ 3 (matrix_linear_eq_lem_120 D α y)‖ ^ 2 * matrixMatrixDef_4 D (matrix_linear_eq_lem_120 D α y) ^ k ≤ b * (‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k)
def IsComplexAnalyticLePred4 : Prop := ∀ α, ArtinGaloisNs2100 D R α → ∀ y ∈ D.X, (core_arithmetic_exists_lem_920 C (matrix_linear_eq_lem_120 D α y) / b) ^ b ≤ core_arithmetic_exists_lem_920 C y
def IsNormLePred50 : Prop := ∀ y ∈ D.X, ‖C.θ 3 y‖ ≤ mvpoly_poly_coeff_ne_zero_lem b y ∧ 1 ≤ mvpoly_poly_coeff_ne_zero_lem b y * ‖C.θ 3 y‖
def IsExpNormExistsPred20 : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ a : D.MatrixLinearNs1498, LinearRecurrenceNs138 b a ∧ arithmeticAction γ y ∈ a.set ∧ core_arithmetic_exists_lem_920 C y ≤ b * Real.exp (-(‖arithmeticAction γ y‖ / b))
def IsExpNormLePred2 : Prop := ∀ y ∈ D.X, Real.exp (-(b * (1 + ‖y‖))) ≤ core_arithmetic_exists_lem_920 C y
def IsDetDerivNormExistsPred : Prop := ∀ c : ComplexAnalyticNs30 D, IsArtinGaloisEqPred1018 ℂ R c.B → ∀ x ∈ IsCoreArithmeticEqPred2670 D R, ∀ t i₀, CoreArithmeticNs1730 D t → (∀ i, ‖MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) → C.θ 3 (t *ᵥ x) i₀ ≠ 0 →
  ∃ I : Fin c.N → _, (core_arithmetic_exists_lem_920 C (t *ᵥ x) / b) ^ b ≤ ‖(fderiv ℂ (fun v => MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
def IsExpNormExistsPred8 : Prop := ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ core_arithmetic_exists_lem_920 C y → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ‖arithmeticAction γ y‖ ≤ b * (1 + Y)
def IsNormExistsPred38 : Prop := ∀ k, (∀ i, D.ArtinGaloisNs1316 3 k (C.θ 3 · i)) → ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
  core_arithmetic_exists_lem_920 C y * ((1 + ‖arithmeticAction γ y‖) * (1 + ‖C.θ 3 y‖ ^ 2 * matrixMatrixDef_4 D y ^ k)) ^ R ≤ b
def IsComplexAnalyticExistsPred64 : Prop := ∃ q ≤ b, 0 < q ∧ ∀ m ≤ R, ∀ y ∈ D.X, ∃ α, MatrixLinearNs2350 D q α ∧ core_arithmetic_exists_lem_920 C y ≤ b * core_arithmetic_exists_lem_920 C (matrix_linear_eq_lem_120 D α y) ^ m
def IsAnalyticDetDerivExistsPred2 : Prop := ∀ c : ComplexAnalyticNs30 D, IsArtinGaloisEqPred1018 ℂ R c.B → ∀ x ∈ IsCoreArithmeticEqPred2670 D R, ∀ t r, CoreArithmeticNs1730 D t → r = (core_arithmetic_exists_lem_920 C (t *ᵥ x) / b) ^ b →
  ∃ (i₀ : _) (I : Fin c.N → _), r ≤ 1 ∧ (∀ i, ‖MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd x) r) ∧
    (∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (c.cd x)).det‖
end
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def ComplexAnalyticNs36 (P : PolynomialRingsNs280 → ℕ → ℕ → Prop) : Prop := ∀ D R b, ArtinGaloisNs818 D R → F R ≤ b → P D R b
def IsSubmodulePropPred4 (P : ∀ {D : PolynomialRingsNs280}, ℕ → ℕ → D.LinearRecurrenceNs6 → Prop) : Prop := ComplexAnalyticNs36 F fun D R b => P R b (S.C D)
def IsCardExistsPred114 := ComplexAnalyticNs36 F fun D _ => IsComplexAnalyticMemPred6 D
def IsDedekindZetaDiffOnDiffExistsPred := ComplexAnalyticNs36 F fun D _ => IsNcardAbsLePred20 D
def IsDetIffPred8 := ComplexAnalyticNs36 F IsComplexAnalyticExistsPred56
def IsAbsNeZeroPred26 := ComplexAnalyticNs36 F fun D _ => IsNormAbsEqZeroPred D
def matrixLinearDef_298 := ComplexAnalyticNs36 F fun D R b => MatrixLinearNs1524 D R b
def complexAnalyticDef_10 := ComplexAnalyticNs36 F IsComplexAnalyticExistsPred30
def complexAnalyticDef_124 := ComplexAnalyticNs36 F IsNormLePred40
def IsDiffAbsExistsPred := ComplexAnalyticNs36 F fun D _ => IsNormAbsLePred8 D
def IsDiffExistsPred10 := ComplexAnalyticNs36 F IsComplexAnalyticExistsPred38
def complexAnalyticDef_122 := ComplexAnalyticNs36 F fun D _ => IsNormSumExistsPred4 D
def complexAnalyticDef_104 := ComplexAnalyticNs36 F fun D _ => IsAnalyticNormMemPred2 D
def complexAnalyticDef_100 := ComplexAnalyticNs36 F fun D _ => IsPrimeCardExistsPred4 D
def CombinatoricsGraphNs366 := ComplexAnalyticNs36 F fun D _ => IsComplexAnalyticExistsPred D
def ConvexMeasureNs2026 := ComplexAnalyticNs36 F IsNormExistsPred44
def MatrixLinearNs698 := ComplexAnalyticNs36 F fun D _ => IsComplexAnalyticExistsPred58 D
def MatrixLinearNs826 := ComplexAnalyticNs36 F IsComplexAnalyticEqPred214
def IsMatrixExistsPred44 := ComplexAnalyticNs36 F fun D _ => IsNormLePred20 D
def IsExpNormExistsPred6 := ComplexAnalyticNs36 F IsNormLePred26
def CardStruct2 := ComplexAnalyticNs36 F IsExpNormExistsPred2
def IsMatrixLinearEqPred1446 := IsSubmodulePropPred4 F S IsMvpolyPolyNormLePred2
def IsMatrixLinearExistsPred430 := IsSubmodulePropPred4 F S IsNormLePred46
def wittDef := IsSubmodulePropPred4 F S IsComplexAnalyticLePred4
def IsDetNormEqPred := IsSubmodulePropPred4 F S fun _ => IsNormLePred50
def TensorLiouvilleNs96 := IsSubmodulePropPred4 F S fun _ => IsExpNormExistsPred20
def IsFinrankExistsPred28 := IsSubmodulePropPred4 F S fun _ => IsExpNormLePred2
def MvpolyPolyMatrixStruct36 := IsSubmodulePropPred4 F S IsDetDerivNormExistsPred
def IsExpNormAbsExistsPred2 := IsSubmodulePropPred4 F S fun _ => IsExpNormExistsPred8
def complexAnalyticDef_18 := IsSubmodulePropPred4 F S IsNormExistsPred38
def IsIdealTotDegLtPred := IsSubmodulePropPred4 F S IsComplexAnalyticExistsPred64
def complexAnalyticDef_108 := IsSubmodulePropPred4 F S IsAnalyticDetDerivExistsPred2
theorem ComplexAnalyticNs36.up {F F' P} (h : ComplexAnalyticNs36 F P) (l : ∀ R, F R ≤ F' R) : ComplexAnalyticNs36 F' P := fun D R b s k => h D R b s ((l R).trans k)

end PureShimuraBounds.PolynomialRingsNs736
