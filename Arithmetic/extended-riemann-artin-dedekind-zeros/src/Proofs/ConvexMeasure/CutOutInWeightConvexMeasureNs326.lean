module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

structure ConvexMeasureNs326 (c : ℕ) (Θ : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ]
    [DecidableEq Φ] (k₀ : ℤ) (z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ : ℝ) : Prop where
  env : CoreArithmeticNs2200.ConvexMeasureNs1330 c Θ sc h η (Fintype.card (ArtinGaloisNs1314 Φ β r))
  val_fld_5334 : (convexMeasureDef_68 β r : ℝ) ≤ Θ
  core_arithmetic_le_lem_4808 : z ≤ Θ
  exp_le_of_log_lem_10 : Real.exp (-(k₀ * η)) ≤ Θ
  prop_fld_358 : 1 / β ≤ Θ
  r_le : r ≤ sc.n
  abelian_heights_eq_lem_2442 : CoreArithmeticNs2200.ConvexMeasureNs848 w sc h η r k₀ (logDef_50 η) h_step_hyp_43606 US zc
  prop_fld_536 : h_step_hyp_43606 ≤ lo
  prop_fld_1306 : h_step_hyp_43606 ≤ sc.T ^ (1 / 2000 : ℝ)
  log_le_fld_10 : U + 30 * Real.log sc.T ≤ US
  prop_fld_1702 : US ≤ sc.T ^ (1 / 1000 : ℝ)
  combinatorics_graph_le_lem_2790 : z + 20 * Real.log sc.T + sc.T ^ (1 / 2000 : ℝ) ≤ U
  log_le_lem_208 : Real.log h ≤ sc.T ^ (1 / 4000 : ℝ)
  val_fld_6110 : h_step_hyp_43606 + 2 * sc.T ^ (1 / 4000 : ℝ) + 40 * Real.log sc.T ≤ US
  card_le : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ)
  prop_fld_1886 : h_step_hyp_43606 ≤ Θ ^ 2
  prop_fld_1998 : 0 ≤ δ
  prop_fld_2366 : 0 ≤ δ₁
  prop_fld_1642 : 0 ≤ o
  convex_measure_le_lem_1218 : 0 ≤ e
  prop_fld_1696 : 0 ≤ Λ

theorem ConvexMeasureNs326.mono {c c' : ℕ} {Θ : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ : ℝ} (hc : c ≤ c')
    (hR : ConvexMeasureNs326 c' Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ) :
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ :=
  { hR with env := CoreArithmeticNs2200.ConvexMeasureNs1330.mono hc hR.env }

end ArtinDedekindLSeries.CutOutInWeight
