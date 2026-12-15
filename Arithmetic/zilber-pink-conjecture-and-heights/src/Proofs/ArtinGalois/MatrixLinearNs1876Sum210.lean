import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474
import Proofs.MatrixLinear.BMatrixLinearExpansion

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura Matrix
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 absDef_314 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 TensorLiouvilleNs68 artinGaloisDef_132)
open CoreArithmeticNs1418 (E CoreArithmeticNs3170)
open PureShimuraBounds.B (IsMatrixLinearExistsPred262 IsFinrankEqPred22)
open PureShimura.CoreArithmeticNs3740 (ConvexMeasureNs1758 matrixDef_582)
open Module (finrank)
def sumDef_210 {g : ℕ} (τ : ArtinGaloisNs1088 g) (N : ℕ) : Prop := τ ∈ absDef_314 g ∧ ∃ U : Set (AbelianHeightsNs14 g ℤ), (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧
  artinGaloisDef_132 τ * A.map Int.cast = A.map Int.cast * artinGaloisDef_132 τ ∧ matrixDef_582 A ≤ N) ∧ artinGaloisDef_132 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U)
def IsArtinGaloisLtPred24 : Prop := ∀ g M, 0 < M → CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g ∣ M → CoreArithmeticNs3170 g M (E 90 M) ∧ CoreArithmeticNs1418.PolynomialRingsNs1464 g M (E 90 M)
def IsFinrankExistsPred96 : Prop := ∀ g M b, CoreArithmeticNs3170 g M b → CoreArithmeticNs1418.PolynomialRingsNs1464 g M b → ∃ c ≤ A 30 b, ∀ (τ : ArtinGaloisNs1088 g) N, sumDef_210 τ N →
  ∃ k, MatrixLinearNs2372.MatrixLinearNs1854.ArtinGaloisNs846 M k τ ∧ finrank ℚ k ≤ (N + 2) ^ c ∧ MatrixLinearNs2372.MatrixLinearNs1854.PolynomialRingsNs56 M k τ ((N + 2) ^ c)
def IsFinrankLePred64 : Prop := ∀ R (k : IntermediateField ℚ ℂ) z, ContainsSpecialLinear R → FiniteDimensional ℚ k → finrank ℚ k ≤ R → z ∈ k → W.CombinatoricsGraphNs186 R z → PolynomialRingsNs410 (A 3 R) z
def IsNormExistsPred76 : Prop := ∀ g M 𝒯, MatrixLinearNs2372.ConvexMeasureCellNs8 g M 𝒯 → ∀ (D : PolynomialRingsNs280) r τ B q p b 𝒥, W.IsPolynomialRingsNeZeroPred D → ConvexMeasureNs1758 (g := g) D 1 r τ B q → CoreArithmeticNs3740.CoreArithmeticNs1748 D 1 τ p b 𝒥 →
  ∀ Γ Y k f, CoreArithmeticNs3740.ConvexMeasureCellNs8 D Γ Y → CoreArithmeticNs3740.CoreArithmeticStepNs2 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖CoreArithmeticNs3740.absMeasurableDef D τ M b 𝒥 y‖ ^ k
def IsArtinGaloisExistsPred184 : Prop := B.IsSubmodulePropPred4 fun D g _ c R => IsMatrixLinearExistsPred262 g R → ∀ τ, B.SchemesCurvesNs922 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g,
  TensorLiouvilleNs68 (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = MatrixLinearNs2372.arithmeticAction δ.1 (τ x) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, IsFinrankEqPred22 τ γ δ
def IsFinrankLogAbsExistsPred : Prop := B.IsSubmodulePropPred4 fun D _ _ c R => ∀ τ, B.SchemesCurvesNs922 c τ → ∀ y, PolynomialRingsNs1402.CoreArithmeticNs782 D R y → sumDef_210 (τ y) (A 30 R)
def IsPolynomialRingsExistsPred364 (F : ℕ → ℕ) : Prop := ∀ D R, ArtinGaloisNs818 D R → W.IsPolynomialRingsNeZeroPred D → (∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) → PolynomialRingsNs1402.CoreArithmeticNs1474 D (F R)
def IsPolynomialRingsEqPred1328 : Prop := ∀ F, PolynomialRingsNs712 F → MatrixLinearNs1292.IsMatrixLinearExistsPred480 F → MatrixLinearNs1292.IsPolynomialRingsExistsPred364 F → IsPolynomialRingsExistsPred364 (IsCombinatoricsGraphLePred60 F)
def IsArtinGaloisEqPred1030 : Prop := B.IsAbsMemPred40 → B.IsMatrixLinearExistsPred190 → B.IsMatrixLinearExistsPred622 → B.CardStruct106 → B.IsMatrixLinearExistsPred318 → B.IsCardMemPred4 → IsArtinGaloisLtPred24 → IsFinrankExistsPred96 → IsFinrankLePred64 → IsNormExistsPred76 → IsArtinGaloisExistsPred184 → IsFinrankLogAbsExistsPred →
  ∀ F, PolynomialRingsNs712 F → PolynomialRingsNs1402.IsPolynomialRingsEqPred606 (IsCombinatoricsGraphLePred60 F)
end PureShimuraBounds.MatrixLinearNs1876
