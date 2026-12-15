module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482AbsLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}

theorem convex_measure_le_of_zmod_lem_54 (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q b) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    dist (J.Y X) (J'.Y X) ≤ √(zmodDef_336 sc.n a b) + 20 * √(sc.e * sc.T) := by
  have h1 := J.abs_le_of_zmod_lem w hX
  have h2 := J'.abs_le_of_zmod_lem w hX
  have h3 := J.abs_le_lem_896 w J' hX
  have hd := abs_le_lem_16 (J.Y X) (J'.Y X)
  have he : 0 ≤ sc.e * sc.T := by have := sc.polynomial_rings_lt_lem_40; have := sc.artin_galois_le_lem_1846; positivity
  unfold zmodDef_336
  set D := sumIntegralDef sc.n a a + sumIntegralDef sc.n b b - 2 * sumIntegralDef sc.n a b with hD
  have hsq : dist (J.Y X) (J'.Y X) ^ 2 ≤ D + 400 * (sc.e * sc.T) := by
    rw [hd, hD]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have det_eq_lem_132 := Real.sqrt_nonneg (sc.e * sc.T)
  have h_le_hyp_13608 := Real.sq_sqrt he
  have h_prod_le_hyp_10 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

theorem convex_measure_le_of_log_zmod_lem_12 {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc)
    (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (IsAnalyticDetDerivLePred : w.ConvexMeasureNs1206 sc Q b)
    (MatrixLinearNs1444 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_step_hyp_55514 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514)
    {ζ : ZmodLogZmodStruct w sc q a} {ζ' : ZmodLogZmodStruct w sc q b} (hζ : AbsZmodStruct2 ζ)
    (hζ' : AbsZmodStruct2 ζ') {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    dist (ζ.Y X) (ζ'.Y X) ≤ √(zmodDef_336 sc.n a b) + √(2 / sc.T + tendstoDef sc 2 ^ 2 / 50) := by
  have h1 := hζ.finrank_abs_zmod_eq_lem X hX
  have h2 := hζ'.finrank_abs_zmod_eq_lem X hX
  have h3 := abs_le_of_log_zmod_lem hQ h_step_hyp_55370 hT CoreArithmeticNs896 IsAnalyticDetDerivLePred MatrixLinearNs1444 h_step_hyp_7920 hζ hζ' hX
  have hd := abs_le_lem_16 (ζ.Y X) (ζ'.Y X)
  have hT : 0 < sc.T := by have := sc.artin_galois_le_lem_1846; linarith
  have hc : 0 ≤ tendstoDef sc 1 := by unfold tendstoDef; positivity
  have he : 0 ≤ 2 / sc.T + tendstoDef sc 2 ^ 2 / 50 := by positivity
  unfold zmodDef_336
  set D := sumIntegralDef sc.n a a + sumIntegralDef sc.n b b - 2 * sumIntegralDef sc.n a b with hD
  set E := 2 / sc.T + tendstoDef sc 2 ^ 2 / 50 with hE
  have hsq : dist (ζ.Y X) (ζ'.Y X) ^ 2 ≤ D + E := by
    rw [hd, hD, hE]
    have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
    have : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    nlinarith
  have hs1 := Real.sqrt_nonneg D
  have det_eq_lem_132 := Real.sqrt_nonneg E
  have h_le_hyp_13608 := Real.sq_sqrt he
  have h_prod_le_hyp_10 : D ≤ √D ^ 2 := by
    rcases le_or_gt 0 D with h0 | h0
    · rw [Real.sq_sqrt h0]
    · nlinarith [sq_nonneg (√D)]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1482
