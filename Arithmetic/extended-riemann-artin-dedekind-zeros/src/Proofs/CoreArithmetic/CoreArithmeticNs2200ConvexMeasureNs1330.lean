module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree

structure ConvexMeasureNs1330 (c : ℕ) (Θ : ℝ) (sc : CoreArithmeticNs3364) (h η : ℝ) (M : ℕ) : Prop where
  polynomial_rings_exists_lem_300 : ConvexMeasureNs1482.IsTendstoEqPred20 sc
  tot_deg_le_lem_36 : sc.e ≤ (sc.T ^ c)⁻¹
  prop_fld_1580 : h⁻¹ ≤ sc.τ
  convex_measure_le_lem_1784 : (h * sc.T) ^ c ≤ sc.lo
  prop_fld_1558 : (h * sc.T) ^ c ≤ sc.ω.Λ
  prop_fld_1294 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  artin_galois_le_lem_1012 : sc.Y ≤ 2 * sc.lo
  prop_fld_2206 : (h * sc.T) ^ c ≤ sc.G
  prop_fld_1010 : Θ ^ c ≤ sc.T
  polynomial_rings_le_lem_1844 : sc.T ^ c ≤ h
  prop_fld_500 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  val_fld_6058 : 0 < η
  prop_fld_1322 : η ≤ Θ ^ (-(c : ℝ))
  log_le_lem_1572 : Real.log sc.T ≤ Θ
  log_le_fld_64 : Real.log sc.Y ≤ Θ
  log_le_fld_74 : sc.n * Real.log sc.Y ≤ Θ
  prop_fld_2004 : sc.T ^ (-(1 / 2 : ℝ)) ≤ η
  prop_fld_1654 : sc.G ^ c ≤ sc.ω.Λ

end ArtinDedekindLSeries.CoreArithmeticNs2200
