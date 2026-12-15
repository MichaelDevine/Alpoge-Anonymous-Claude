module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532
open AnalyticZeroFree

structure LogStruct46 (ce c : ℕ) (B x : ℝ) (sc : CoreArithmeticNs3364) (h : ℝ) : Prop where
  artin_galois_le_lem_1846 : x ^ c ≤ sc.T
  inj_le_lem_42 : sc.n ≤ ⌈x⌉₊
  prop_fld_1580 : h⁻¹ ≤ sc.τ
  prop_fld_1688 : sc.T ^ c ≤ h
  convex_measure_le_lem_1784 : (h * sc.T) ^ c ≤ sc.lo
  prop_fld_1558 : (h * sc.T) ^ c ≤ sc.ω.Λ
  prop_fld_1294 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  artin_galois_le_lem_1012 : sc.Y ≤ 2 * sc.lo
  log_le_fld_68 : Real.log sc.Y ≤ B * Real.log x
  prop_fld_2206 : (h * sc.T) ^ c ≤ sc.G
  prop_fld_1084 : sc.G ^ c ≤ sc.ω.Λ
  polynomial_rings_iff_lem_178 : sc.e = (sc.T ^ ce)⁻¹
  prop_fld_2040 : sc.T * h⁻¹ ≤ sc.τ

end ArtinDedekindLSeries.ConvexMeasureNs1532
