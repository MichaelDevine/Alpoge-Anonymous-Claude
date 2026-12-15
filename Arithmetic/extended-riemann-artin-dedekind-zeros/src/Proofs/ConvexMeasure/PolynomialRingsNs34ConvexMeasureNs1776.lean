module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

structure ConvexMeasureNs1776 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {Pl h_step_hyp_49496 σ : Type} [Fintype σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) (H : ℝ) : Prop where
  prime : q₀.Prime
  artin_galois_le_lem_2970 : (q₀ : ℝ) ≤ sc.T
  contNormDef : l + L ≤ g.K
  log_exp_le_lem_162 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  depth : m ≤ sc.n
  convex_measure_eq_lem_2594 : ∀ α, ConvexMeasureNs1910 m (st α)
  le_one : ∀ α j μ, st α j μ ≤ 1
  tiles : ∀ α, g.CoreArithmeticNs2604 (st α)
  supp : ∀ α j μ, st α j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i
  CombinatoricsGraphNs350 : IsConvexMeasureLePred78 e st
  convex_measure_le_lem_1188 : ∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α
  prop_fld_278 : ∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α
  prop_fld_720 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α
  log_fld_2 : ∀ α, Real.log (Q α) ≤ sc.T / 100
  val_fld_5682 : IsConvexMeasureLePred28 e Q (H * (g.β * sc.T) ^ c) 1
  convex_measure_eq_zero_lem_708 : 1 ≤ H
  log_le_fld_70 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)
  card_le : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)

end ArtinDedekindLSeries.PolynomialRingsNs34
