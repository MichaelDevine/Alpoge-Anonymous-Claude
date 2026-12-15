module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1628
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsArtinGaloisEqPred842 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) : ℕ := IsLogCardNeZeroPred (g.β * sc.T ^ 2) sc.T

namespace ArtinGaloisNs2146
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
  (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)

def R₀ : ℕ := ⌈2 * MatrixLinearNs2022.MatrixLinearNs298 * sc.T ^ 4⌉₊ + 4

def MatrixLinearNs814 : ℝ := sumDef_546 sc.n MatrixLinearNs2022.b

def D₁ : ℝ := sumIntegralDef_2 sc.n (MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ)) (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ))

def polynomialRingsDef_1168 (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some γ, τ'))

end ArtinGaloisNs2146

structure ArtinGaloisStruct100 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
    {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  h_inj_hyp_130 : Function.Injective cN
  prop_fld_1922 : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  prop_fld_2258 : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : ConvexMeasureNs2026.Data2 w.W.M k
  hg : ∀ v, D.g v = toF (coreArithmeticDef_198 ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = MatrixLinearNs2022.R₀
  err : ℝ
  convex_measure_le_lem_1566 : 0 ≤ err
  core_arithmetic_le_lem_4212 : err ≤ g.β ^ 2 * sc.T ^ 30
  h_step_hyp_16448 : ∀ v, (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * MatrixLinearNs2022.MatrixLinearNs814 + err
  norm_eq_lem_460 : (k : ℝ) ^ 2 * MatrixLinearNs2022.MatrixLinearNs814 - 2 * k * MatrixLinearNs2022.D₁ - err ≤ norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2
  matrix_linear_le_lem_882 : D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ k * MatrixLinearNs2022.D₁ + err
  card_abs_le_of_inj_lem : 3 * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ err
  h_sqrt_le_hyp_50 : Real.sqrt MatrixLinearNs2022.MatrixLinearNs814 ≤ g.β * sc.T ^ 3
  neg : ∀ MatrixLinearNs2220 : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * sumDef_352 sc.n MatrixLinearNs2022.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, tensorLiouvilleDef_126 (D.z v) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W)
  prop_fld_1622 : ∀ u : 𝓞 L, (∀ v, MatrixLinearNs2022.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : towerBound → Θ), MatrixLinearNs1134 Z → ∀ κ : Θ → 𝓞 L,
      card_abs_prod_le_lem (fun o => κ (Z o) ≠ MatrixLinearNs2022.V none o + u * MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr MatrixLinearNs2022.j ∉ A₀ → (∀ γ ∈ A₀, IsConvexMeasureEqPred184 (MatrixLinearNs2022.U γ) Z) →
      ∃ y : w.W.M.F, ConvexMeasureNs836 y (IsArtinGaloisEqPred842 sc g) ∧ dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 ∧
        k * MatrixLinearNs2022.polynomialRingsDef_1168 t A₀ - 2 * err ≤ D.matrixLinearDef_38.matrixDef_630 (toF (coreArithmeticDef_198 (MatrixLinearNs2022.τ • u))) y (IsArtinGaloisEqPred842 sc g)
  prop_fld_2176 : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : towerBound → Θ), MatrixLinearNs1134 Z → ∀ κ : Θ → 𝓞 L,
      card_abs_prod_le_lem (fun o => κ (Z o) ≠ MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr MatrixLinearNs2022.j ∉ A₀ → (∀ γ ∈ A₀, IsConvexMeasureEqPred184 (MatrixLinearNs2022.U γ) Z) →
      ∃ y : w.W.M.F, ConvexMeasureNs836 y (IsArtinGaloisEqPred842 sc g) ∧ dist y (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 ∧
        k * MatrixLinearNs2022.polynomialRingsDef_1168 t A₀ - 2 * err ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 (OnePoint.infty : OnePoint L)) y (IsArtinGaloisEqPred842 sc g)
  prop_fld_1014 : ∀ u : 𝓞 L, (∀ v, MatrixLinearNs2022.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : towerBound → 𝓞 L, Loc V₀ → card_abs_prod_le_lem (fun o => V₀ o ≠ MatrixLinearNs2022.V none o + u * MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((((MatrixLinearNs2022.τ • u : 𝓞 L)) : L), 1)).matrix_linear_eq_lem_3254) (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) ≤
        g.β / sc.T ^ 9
  prop_fld_2254 : ∀ x : w.W.M.F,
    w.ArtinGaloisNs2986 sc (MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ)) MatrixLinearNs2022.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.matrixLinearDef_38.convex_measure_eq_lem_120 q).integrable_integral_eq_of_tendsto_lem| ≤ k * g.β / sc.T ^ 100

end AnalyticZeroFree.Field.Quantitative
