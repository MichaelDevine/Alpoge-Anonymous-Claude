module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart15
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsMatrixLinearEqPred90 (w : CombinatoricsGraphNs232 L) (c₁ k : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (sc' : CoreArithmeticNs3364) : Prop :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.ArtinGaloisNs1530 c₁ sc' g

structure ArtinGaloisNs2172 (w : CombinatoricsGraphNs232 L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (sumDef_204 : κ → ℕ)
    [∀ α, NeZero (sumDef_204 α)] (matrix_linear_exists_lem_1364 : ℕ) [NeZero matrix_linear_exists_lem_1364] where
  sc : CoreArithmeticNs3364
  sc₁ : CoreArithmeticNs3364
  g : CoreArithmeticNs2422
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 c sc g
  prop_fld_2004 : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : CoreArithmeticNs226 L
  val_fld_1670 : p₀.1.P = q₀
  prop_fld_272 : (q₀ : ℕ) ∈ primeAbsDef_8 L
  prop_fld_2394 : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  scheme_eq_lem_284 : κ → TowerConstants g Lp
  iA : κ → ℕ
  artinGaloisDef_970 : κ → ℕ
  core_arithmetic_ne_lem_180 : g.K ≤ 2 * Lp
  exp_le_fld_16 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K
  prop_fld_364 : ∀ α i, iA α ≤ i → i < artinGaloisDef_970 α → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 1
  prop_fld_1132 : ∀ α i, artinGaloisDef_970 α ≤ i → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 0
  prop_fld_262 : ∀ α, (scheme_eq_lem_284 α).n ≤ sc.n
  Qs : Finset Nat.Primes
  prop_fld_1326 : ∀ Q ∈ Qs, CoreArithmeticNs3170 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (artinGaloisDef_970 α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  prop_fld_952 : ∀ α, sumDef_204 α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  prop_fld_516 : ∀ α, matrix_linear_exists_lem_1364 = sumDef_204 α * v' α
  card_le_fld_26 : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((scheme_eq_lem_284 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  prop_fld_1288 : sc.T ^ c ≤ (v₁ : ℝ)
  prop_fld_2150 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  val_fld_4556 : (Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364 ≤ z
  core_arithmetic_le_lem_4808 : z ≤ sc.T
  prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 sc₁ 1 (sumDef_204 α) (g.sumDef_520 (iA α) (artinGaloisDef_970 α))
  JB : ∀ α, w.ConvexMeasureNs1206 sc σ matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α))
  R : ℝ
  complex_analytic_eq_lem_248 : ℝ
  sumDef_148 : ℝ
  ε : ℝ
  val_fld_5160 : w.CoreArithmeticNs3442 prop_fld_1008 R complex_analytic_eq_lem_248 ε
  val_fld_6306 : w.CoreArithmeticNs3442 JB R sumDef_148 ε
  prop_fld_898 : 1 ≤ R
  prop_fld_950 : R ^ c ≤ g.β
  prop_fld_1762 : complex_analytic_eq_lem_248 ≤ sc.G
  prop_fld_1282 : sumDef_148 ≤ sc.G
  prop_fld_312 : 0 ≤ ε
  card_le_lem_534 : ε ≤ 1
  Ps : Finset (CoreArithmeticNs226 L)
  prop_fld_2152 : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.artinGaloisDef_1328 < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (artinGaloisDef_970 α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → CoreArithmeticNs226 L → ℝ
  val_fld_2002 : CoreArithmeticNs226 L → ℝ
  prop_fld_460 : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  polynomial_rings_le_lem_132 : ∀ α p, s α p ≤ val_fld_2002 p
  prop_fld_1226 : ∀ p, 0 ≤ val_fld_2002 p
  a₂ : ℝ
  prop_fld_528 : g.β / sc.T ≤ a₂
  prop_fld_1508 : a₂ ≤ g.β * sc.T
  exp_fld : ∀ α, g.β * Real.exp (artinGaloisDef_970 α * g.η) ≤ a₂
  sc' : CoreArithmeticNs3364
  val_fld_582 : CoreArithmeticNs3364
  val_fld_3164 : CoreArithmeticNs3364
  h_step_hyp_62008 : CoreArithmeticNs3364
  inner' : IsMatrixLinearEqPred90 w c₁ 20 sc g sc'
  val_fld_4912 : IsMatrixLinearEqPred90 w c₁ k sc g val_fld_3164
  n₁' : val_fld_582.n = 1
  ω₁' : val_fld_582.ω = sc'.ω
  T₁' : val_fld_582.T = sc'.T
  e₁' : val_fld_582.e = sc'.e
  τ₁' : val_fld_582.τ = sc'.τ
  val_fld_2232 : val_fld_582.G = sc'.G
  val_fld_1398 : val_fld_582.lo = sc'.lo
  Y₁' : val_fld_582.Y = sc'.Y
  h_step_hyp_17712 : h_step_hyp_62008.n = 1
  h_step_hyp_7404 : h_step_hyp_62008.ω = val_fld_3164.ω
  h_step_hyp_31024 : h_step_hyp_62008.T = val_fld_3164.T
  h_step_hyp_59484 : h_step_hyp_62008.e = val_fld_3164.e
  h_step_hyp_46354 : h_step_hyp_62008.τ = val_fld_3164.τ
  h_step_hyp_52108 : h_step_hyp_62008.G = val_fld_3164.G
  h_step_hyp_5216 : h_step_hyp_62008.lo = val_fld_3164.lo
  h_step_hyp_770 : h_step_hyp_62008.Y = val_fld_3164.Y
  N : ℕ
  convex_measure_le_lem_744 : 0 < N
  convex_measure_le_lem_1188 : sc'.T ^ c₁ ≤ N
  exp_le_lem_612 : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end AnalyticZeroFree.Field.Quantitative
