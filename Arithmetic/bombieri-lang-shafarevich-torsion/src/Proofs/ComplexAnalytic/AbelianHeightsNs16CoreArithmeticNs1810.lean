import Proofs.LinearRecurrence.PureShimuraSubmodule162
import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2
import Proofs.MatrixLinear.LieMatrixLinearLe
import Proofs.CombinatoricsGraph.MatrixLinearNs1270CombinatoricsGraphNs

set_option autoImplicit false
noncomputable section
namespace PureShimura.AbelianHeightsNs16
open Matrix Complex MvPolynomial
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 AbelianHeightsNs314)

section
variable (D : PolynomialRingsNs280)
def CoreArithmeticNs1810 (Γ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y
def matrixMatrixDef_114 (Γ : Subgroup (matrixLinearDef_768 D.n)) : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) := {f | ∃ k, D.ComplexAnalyticNs154 f ∧ CoreArithmeticNs1810 D Γ k f ∧ AbelianHeightsNs314 D k f}
def IsNcardAbsEqZeroPred (M : ℕ) (Λ : Subgroup (matrixLinearDef_768 D.n)) : Prop := Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ (Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 M)).FiniteIndex
def ConvexMeasureNs1494 (M : ℕ) {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.ArtinGaloisNs1316 M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def matrix_norm_sum_eq_lem (B₀ : MatrixLinearNs718 D.L D.y₀) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Matrix (Fin D.n) (Fin (matrixLinearDef_510 D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def combinatoricsGraphDef_36 {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def PolynomialRingsNs2058 {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def IsComplexAnalyticLtPred2 (P : ∀ (D : PolynomialRingsNs280) (_ : ℕ) (κ : Type) [Fintype κ], (IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def IsMatrixLinearExistsPred404 : Prop := ∀ D : PolynomialRingsNs280, ∃ (B₀ : MatrixLinearNs718 D.L D.y₀) (T : MatrixLinearNs718 D.L D.y₀ → IsPolynomialRingsEqPred490 D.n ℂ) (d : MatrixLinearNs718 D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (matrixLinearDef_510 D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, IsFrame D.L D.y₀ y (matrix_norm_sum_eq_lem D B₀ y) ∧
    IsFrame D.L D.y₀ y (D.mvpoly_poly_coeff_ne_zero_lem y * of B₀ :) ∧ ‖d (D.mvpoly_poly_coeff_ne_zero_lem y * of B₀ :)‖ * matrixMatrixDef_4 D y = 1 ∧
    ‖((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ y).det‖ = c * matrixMatrixDef_4 D y ∧ (∀ g : CoreArithmeticNs1920 D.n ℂ, d (g * matrix_norm_sum_eq_lem D B₀ y :) = D.detDef_26 g y) ∧
    ∀ F, IsFrame D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = matrix_norm_sum_eq_lem D B₀ y * u ∧ d F = u.det
def IsComplexAnalyticEqPred286 : Prop := Lie.IsFinrankClosedConvexExistsPred → Lie.CoreArithmeticNs1244 → IsMatrixLinearExistsPred404
def IsDiffExistsPred10 : Prop := ∀ D : PolynomialRingsNs280, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def IsMatrixLinearEqPred1564 : Prop := Lie.IsFinrankClosedConvexExistsPred → Lie.CoreArithmeticNs1244 → IsMatrixLinearExistsPred404 → IsDiffExistsPred10
def IsAnalyticContNormExistsPred : Prop := ∀ D : PolynomialRingsNs280, (∀ g, D.ComplexAnalyticNs154 (D.detDef_26 g)) ∧ (∀ f, D.ComplexAnalyticNs154 f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → D.ComplexAnalyticNs154 fun y => f (arithmeticAction γ y)) ∧
  ∀ (ι : Type) (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, D.ComplexAnalyticNs154 (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.ComplexAnalyticNs154 fun y => ∑' i, f i y
def IsComplexAnalyticEqPred2 : Prop := IsMatrixLinearExistsPred404 → IsDiffExistsPred10 → IsAnalyticContNormExistsPred
def IsDiffOnDiffDerivExistsPred4 : Prop := IsComplexAnalyticLtPred2 fun D _ _ _ θ _ => ∀ U y, D.ArtinGaloisNs1668 U y → ∃ (r : ℝ) (Φ : (Fin (D.finrankDef_12 U y) → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.submoduleAbsDef U y) ∧
  (∀ f, D.ComplexAnalyticNs154 f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.finrankDef_12 U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def IsComplexAnalyticEqPred200 : Prop := Lie.IsFinrankClosedConvexExistsPred → Lie.CoreArithmeticNs1244 → F.MatrixLinearNs992 → IsMatrixLinearExistsPred404 → IsDiffExistsPred10 → IsDiffOnDiffDerivExistsPred4

def CoreArithmeticNs938 : Prop := ∀ D : PolynomialRingsNs280, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * matrixMatrixDef_4 D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1,
  CoreArithmeticNs192.MatrixLinearNs1270.CombinatoricsGraphNs D.X (fun γ : Γ => arithmeticAction γ.1) (fun γ => D.detDef_26 (IsAbsPropPred2 D γ.1)) (fun y => √(matrixMatrixDef_4 D y)) fun y => 1 + ‖y‖
def IsComplexAnalyticEqPred106 : Prop := F.CanonicalHeights → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → IsMatrixLinearExistsPred404 → CoreArithmeticNs938
def sumDef_340 (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (arithmeticAction γ.1 y) / D.detDef_26 (IsAbsPropPred2 D γ.1) y ^ k
def IsMatrixLinearExistsPred626 : Prop := ∀ D : PolynomialRingsNs280, ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1, (∀ h ∈ D.IsNormAbsExistsPred8, ∀ᶠ k in Filter.atTop, sumDef_340 D Γ k h ∈ D.IsNormAbsExistsPred8 ∧
    CoreArithmeticNs1810 D Γ k (sumDef_340 D Γ k h) ∧ AbelianHeightsNs314 D k (sumDef_340 D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (arithmeticAction γ.1 y) / D.detDef_26 (IsAbsPropPred2 D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.IsNormAbsExistsPred8, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.IsNormAbsExistsPred8, h * Q ∈ D.IsNormAbsExistsPred8 ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, sumDef_340 D Γ (e * m) (h * Q) p ≠ 0)
def IsComplexAnalyticEqPred320 : Prop := F.CanonicalHeights → IsDiffExistsPred10 → IsAnalyticContNormExistsPred → CoreArithmeticNs938 → IsMatrixLinearExistsPred626
def IsComplexAnalyticIffPred14 : Prop := ∀ D : PolynomialRingsNs280, ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1, matrixMatrixDef_114 D Γ ⊆ D.IsNormAbsExistsPred8 ∧
  (∀ W, MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ) W ↔ MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ abelian_heights_le_lem_94 Γ T → ∃ f ∈ matrixMatrixDef_114 D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def IsComplexAnalyticEqPred94 : Prop := F.CanonicalHeights → IsDiffExistsPred10 → IsAnalyticContNormExistsPred → CoreArithmeticNs938 → IsComplexAnalyticIffPred14
def IsMatrixLinearEqPred424 : Prop := F.CanonicalHeights → IsComplexAnalyticIffPred14 → MvpolyPolyCoeffStruct26
def MvpolyPolyCoeffStruct60 : Prop := ∀ D : PolynomialRingsNs280, ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ W, Closed2 D.L D.y₀ Γ W ↔ MatrixLinearNs2372.F.Closed2 D.X (matrixMatrixDef_114 D Γ) W
def IsComplexAnalyticEqPred134 : Prop := F.CanonicalHeights → IsMatrixLinearExistsPred404 → IsAnalyticContNormExistsPred → MvpolyPolyCoeffStruct60

def IsCompactNormExistsPred : Prop := IsComplexAnalyticLtPred2 fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K
def IsConvexMeasureEqPred40 : Prop := IsDiffExistsPred10 → IsCompactNormExistsPred
def IsComplexAnalyticEqPred316 : Prop := IsZetaLseriesLtPred2 fun D _ _ _ θ => ∀ U y, D.ArtinGaloisNs1668 U y → PolynomialRingsNs2058 (combinatoricsGraphDef_36 (fun _ => 1) θ (D.submoduleAbsDef U y)) (D.finrankDef_12 U y + 1)
def IsComplexAnalyticEqPred218 : Prop := MatrixLinearNs2372.F.CoreArithmeticNs124 → MatrixLinearNs2372.F.CoreArithmeticNs234 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → F.MatrixLinearNs992 → ArtinGaloisStruct436 → IsComplexAnalyticEqPred316
def CoreArithmeticNs1416 : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.IsNormAbsExistsPred8, ConvexMeasureNs1494 D M θ k → IsNcardAbsEqZeroPred D M Λ → CoreArithmeticNs1810 D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def IsComplexAnalyticEqPred62 : Prop := F.CanonicalHeights → IsAnalyticContNormExistsPred → CoreArithmeticNs938 → CoreArithmeticNs1416
def MvpolyPolyIdealStruct72 : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    PolynomialRingsNs2058 ((· ∘ Sum.inl) '' S) n → PolynomialRingsNs2058 S n
def IsMatrixLinearLtPred70 : Prop := ∀ D : PolynomialRingsNs280, (∀ M, 0 < M → IsNcardAbsEqZeroPred D 1 (D.core_arithmetic_eq_of_matrix_lem_476 M)) ∧ ∀ Γ, SchemesCurvesGaloisNs D.L D.y₀ Γ → Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 ∧
  ∃ Λ ≤ Γ, IsNcardAbsEqZeroPred D 1 Λ ∧ IsNcardAbsEqZeroPred D 3 Λ ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def IsComplexAnalyticEqPred146 : Prop := F.CanonicalHeights → IsMatrixLinearLtPred70
def IsNcardExistsPred28 : Prop := IsComplexAnalyticLtPred2 fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.IsNormAbsExistsPred8, ConvexMeasureNs1494 D M θ k → IsNcardAbsEqZeroPred D M Λ → CoreArithmeticNs1810 D Λ (k * b) u → D.ArtinGaloisNs1668 U y →
  let A := combinatoricsGraphDef_36 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.submoduleAbsDef U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def IsComplexAnalyticEqPred76 : Prop := MatrixLinearNs2372.MvpolyPolyIdealStruct116 → F.CanonicalHeights → F.MatrixLinearNs992 → F.MatrixLinearNs2856 → F.IsCompactExistsPred → IsMatrixLinearLtPred70 → IsDiffExistsPred10 → IsAnalyticContNormExistsPred → CoreArithmeticNs938 → IsDiffOnDiffDerivExistsPred4 → IsCompactNormExistsPred → IsComplexAnalyticEqPred316 → CoreArithmeticNs1416 → MvpolyPolyIdealStruct72 → IsNcardExistsPred28
def IsPolynomialRingsExistsPred454 : Prop := IsZetaLseriesLtPred2 fun D M _ _ _ => ∀ Λ U y, IsNcardAbsEqZeroPred D M Λ → D.ArtinGaloisNs1668 U y →
  MatrixLinearNs2372.F.Subvariety D.X (matrixMatrixDef_114 D Λ) (abelian_heights_le_lem_94 Λ (D.submoduleAbsDef U y))
def IsComplexAnalyticEqPred42 : Prop := F.CanonicalHeights → F.MatrixLinearNs992 → CoreArithmeticNs938 → IsComplexAnalyticIffPred14 → IsNcardExistsPred28 → IsPolynomialRingsExistsPred454
def IsLogNeZeroPred6 : Prop := ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ matrix_linear_nonempty_lem_12 L →
  SchemesCurvesGaloisNs L J₀ Γ → WellDefined L J₀ Γ
def IsComplexAnalyticEqPred10 : Prop := MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.ArtinGaloisNs32 → MatrixLinearNs2372.F.AbsStruct64 → MatrixLinearNs2372.F.ArtinGaloisStruct496 → MatrixLinearNs2372.F.BinaryPolynomial → F.CanonicalHeights → F.MatrixLinearNs992 → F.PolynomialRingsNs2336 → ArtinGaloisStruct436 → MvpolyPolyCoeffStruct26 → IsMatrixLinearLtPred70 → IsAnalyticContNormExistsPred →
  IsComplexAnalyticIffPred14 → MvpolyPolyCoeffStruct60 → IsPolynomialRingsExistsPred454 → (IsConvexMeasureEqPred2 → IsLogNeZeroPred6) ∧ PolynomialRingsNs58

end PureShimura.AbelianHeightsNs16
