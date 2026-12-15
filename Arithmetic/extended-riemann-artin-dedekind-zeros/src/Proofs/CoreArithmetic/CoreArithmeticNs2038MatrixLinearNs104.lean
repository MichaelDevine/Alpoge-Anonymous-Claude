module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

structure MatrixLinearNs104 (ce c : ℕ) (Θ B x : ℝ) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
    (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ) : Prop where
  prime_val_lt_lem_2 : ConvexMeasureNs1532.LogStruct46 ce c B x sc h
  step : LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1)))
  val_fld_5168 : 0 < β
  prop_fld_1198 : β ≤ 1 / 500
  val_fld_6058 : 0 < η
  prop_fld_1322 : η ≤ 1 / 10000
  prop_fld_2116 : 1 ≤ r
  depth : IsExpNeZeroPred η m g
  coreArithmeticDef_804 : ∀ α k, IsExpLtPred6 η β k → r ≤ g α k
  prop_fld_1722 : k₀ ≤ 0
  combinatorics_graph_le_lem_680 : (m : ℝ) ≤ sc.n
  exp_le_of_log_lem_10 : Real.exp (-(k₀ * η)) ≤ Θ
  val_fld_4388 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  val_fld_3666 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁
  log_le_fld_12 : Real.log q ≤ Θ
  prop_fld_898 : 1 ≤ R
  combinatorics_graph_iff_lem_524 : R ≤ Θ
  nonempty : Nonempty σ₀
  r_le : (r : ℝ) ≤ sc.n
  val_fld_872 : CoreArithmeticNs3798 = sc.T ^ (1 / 1000 : ℝ)
  convex_measure_eq_zero_lem_348 : 0 ≤ D
  prop_fld_2054 : D ≤ h * sc.T
  prop_fld_1642 : 0 ≤ o
  core_arithmetic_le_lem_2186 : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  prop_fld_1998 : 0 ≤ δ
  combinatorics_graph_le_lem_2790 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  core_arithmetic_le_lem_1444 : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  prop_fld_2366 : 0 ≤ δ₁
  prop_fld_1982 : 0 ≤ em
  prop_fld_642 : 0 ≤ h_step_hyp_51048
  convex_measure_le_lem_1218 : 0 ≤ e
  tot_deg_le_lem_36 : e ≤ 1
  prop_fld_574 : h_step_hyp_51048 ≤ sc.T ^ (1 / 100 : ℝ)

def coreArithmeticDef_994 {w : CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] (q₁ : ℕ) [NeZero q₁]
    (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : σ => q)) : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : σ => q) :=
  ConvexMeasureNs1988.smul 10 (IsZmodZmodPropPred38 (1 / 10) (fun _ : σ => q₁) y)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038
