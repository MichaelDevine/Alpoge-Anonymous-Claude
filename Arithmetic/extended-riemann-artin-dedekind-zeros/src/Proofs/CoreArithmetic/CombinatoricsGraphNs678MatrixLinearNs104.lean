module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

structure MatrixLinearNs104 (ce c : ℕ) (Θ B x : ℝ) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] (q q₁ q₁' q₂ q₃ : ℕ)
    (a b : σ → AbelianHeightsNs136) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ) : Prop where
  prime_val_lt_lem_2 : ConvexMeasureNs1532.LogStruct46 ce c B x sc h
  step : LogStruct c Θ sc h η (Fintype.card σ)
  combinatorics_graph_le_lem_680 : (m : ℝ) ≤ sc.n
  r_le : (r : ℝ) ≤ sc.n
  core_arithmetic_le_lem_1480 : ∀ α, (a α).ConvexMeasureSitesNs2 m 0 (logDef_38 η)
  prop_fld_1058 : ∀ α, (b α).ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉
  prop_fld_1722 : k₀ ≤ 0
  exp_le_of_log_lem_10 : Real.exp (-(k₀ * η)) ≤ Θ
  val_fld_4388 : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  val_fld_118 : (q₂ : ℝ) * sc.T ^ 10 ≤ q
  val_fld_496 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₁
  val_fld_706 : (q₁' : ℝ) * sc.T ^ 10 ≤ q₂
  val_fld_96 : (q₃ : ℝ) * sc.T ^ 10 ≤ q₁'
  val_fld_6168 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃
  log_le_fld_12 : Real.log q ≤ Θ
  prop_fld_898 : 1 ≤ R
  combinatorics_graph_iff_lem_524 : R ≤ Θ
  nonempty : Nonempty σ
  convex_measure_eq_zero_lem_348 : 0 ≤ D
  prop_fld_2054 : D ≤ h * sc.T
  val_fld_872 : CoreArithmeticNs3798 = sc.T ^ (1 / 1000 : ℝ)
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

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678
