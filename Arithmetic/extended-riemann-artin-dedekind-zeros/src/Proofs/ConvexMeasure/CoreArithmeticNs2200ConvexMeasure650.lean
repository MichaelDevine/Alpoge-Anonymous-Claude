module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

def convexMeasureDef_650 (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → AbelianHeightsNs136 := convexMeasureDef_692 A fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f α)

structure MatrixLinearNs104 (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (f : σ → ℤ → ℕ)
    (A : ℝ≥0) (q : σ → ℕ) (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0) : Prop where
  polynomial_rings_exists_lem_300 : ConvexMeasureNs1482.IsTendstoEqPred20 sc
  val_fld_6058 : 0 < η
  ideal_prime_card_le_lem_2 : 1 / 2 ≤ A
  core_arithmetic_le_lem_2526 : A ≤ 1
  val_le_lem_24 : ∀ α j, f α j ≤ m
  combinatorics_graph_le_lem_680 : m ≤ sc.n
  CombinatoricsGraphNs350 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1
  ok : ∀ α, (convexMeasureDef_650 A f α).ConvexMeasureSitesNs2 m k₀ k₁
  prop_fld_644 : 0 ≤ k₀
  ratio : Real.exp (k₁ * η) ≤ 1.9
  convex_measure_eq_zero_lem_160 : e.MatrixLinearNs364 a q
  tensor_liouville_eq_lem_354 : ∀ α, ∃ j : ℕ, q α = 2 ^ j
  artin_galois_le_lem_954 : a ≤ 2
  artin_galois_le_lem_1336 : 3 ≤ k
  mvpoly_poly_le_lem_180 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_le_fld_46 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  convex_measure_le_lem_750 : 0 < t
  log_abs_sum_mem_lem_4 : lam = k * (t : ℝ)
  convex_measure_le_lem_2478 : 16 * h ≤ lam
  matrix_linear_le_lem_810 : (t : ℝ) ≤ h
  abelian_heights_eq_lem_3072 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)
  combinatorics_graph_le_lem_480 : 4 ≤ J
  combinatorics_graph_le_lem_1412 : J ≤ sc.T
  prop_fld_518 : 0 ≤ ϖ
  val_fld_5384 : ϖ ^ 2 = 10 * Real.log J / J

def ArtinGaloisStruct162 (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn : ℝ) (wi : ℤ) : Prop :=
  0 ≤ wi ∧ (wi : ℝ) ≤ Hn ∧ ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0

def convexMeasureDef_336 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → AbelianHeightsNs136 :=
  e.IsAbsEqZeroPred8 (convexMeasureDef_650 A f) f (CombinatoricsGraphPairNs.val_exists_lem h η lam)

def convexMeasureDef_124 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [Fintype Pl] (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ)
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (f : σ → ℤ → ℕ) (A : ℝ≥0) (a k c : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) : ℝ :=
  A * h * (∑ π, ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.up π))).wt η m k₀ k₁ - (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.lo π))).wt η m k₀ k₁)) *
      Real.log a +
    Fintype.card σ * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)))

end ArtinDedekindLSeries.CoreArithmeticNs2200
