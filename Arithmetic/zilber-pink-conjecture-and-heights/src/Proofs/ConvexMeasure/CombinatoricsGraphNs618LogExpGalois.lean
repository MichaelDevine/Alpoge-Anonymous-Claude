module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

def IsLogExpGaloisExistsPred (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.artinGaloisDef_1328 ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : ConvexMeasureNs10) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.ConvexMeasureNs78 (lam ^ c) Y → w.ArtinGaloisNs718 ω Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.ArtinGaloisNs814 ω β q n (core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def IsExpGaloisExistsPred (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs2642 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.ArtinGaloisNs814 sc.ω β q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def IsLogGaloisExistsPred (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : CombinatoricsGraphNs232 L) (m : ℕ) (ℓ : ℝ) (sc sc₁ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (Lp : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → w.ArtinGaloisNs1530 c' sc g → w.artinGaloisDef_1328 ≤ ℓ →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (Lp * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (scheme_eq_lem_284 : Fin k → TowerConstants g Lp) (iA artinGaloisDef_970 : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (inf_place_fld_8 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ inf_place_fld_8 ∧ inf_place_fld_8 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (scheme_eq_lem_284 α).n ≤ 2 * m ∧ Lp ≤ iA α ∧ iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (artinGaloisDef_970 α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < artinGaloisDef_970 α → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 1) ∧ (∀ α i, artinGaloisDef_970 α ≤ i → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (scheme_eq_lem_284 α).IsSumLePred6 μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (scheme_eq_lem_284 α).IsSumLePred6 (r α * μ) ≤ (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (scheme_eq_lem_284 α).n ≤ 4 * (∑ α, r α) * inf_place_fld_8 + k * ℓ ^ c ∧
      ∀ (h_ne_hyp_348 h_le_hyp_7382 : L ≃ₐ[ℚ] L) (matrix_linear_exists_lem_1364 : ℕ) [NeZero matrix_linear_exists_lem_1364] (submoduleDef_162 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ matrix_linear_exists_lem_1364 → Real.log matrix_linear_exists_lem_1364 ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ submoduleDef_162 (scheme_eq_lem_284 α).n + 1 ∧ submoduleDef_162 (scheme_eq_lem_284 α).n + 1 ≤ matrix_linear_exists_lem_1364 ∧
          Real.exp (ℓ ^ c) ≤ submoduleDef_162 (scheme_eq_lem_284 α).n + 1) →
        ∀ (prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 sc₁ h_ne_hyp_348 (submoduleDef_162 (scheme_eq_lem_284 α).n + 1) (g.sumDef_520 (iA α) (artinGaloisDef_970 α)))
          (JB : ∀ α, w.ConvexMeasureNs1206 sc h_le_hyp_7382 matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α))),
          w.CoreArithmeticNs3442 prop_fld_1008 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (submoduleDef_162 (scheme_eq_lem_284 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.CoreArithmeticNs3442 JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

end AnalyticZeroFree.Field.Quantitative
