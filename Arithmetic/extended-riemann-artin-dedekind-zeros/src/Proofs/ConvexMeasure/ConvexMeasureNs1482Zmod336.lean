module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogSum12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def zmodDef_336 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  sumIntegralDef n a a + sumIntegralDef n b b - 2 * sumIntegralDef n a b

def zmodZmodDef_162 (Q Q' : ℕ) (x : ZMod Q) (d : ZMod Q') : ZMod Q :=
  x + ((d.val : ℕ) : ZMod Q)

def IsTendstoEqPred20 (sc : CoreArithmeticNs3364) : Prop :=
  (10 : ℝ) ^ 5000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) ∧ sc.e ≤ sc.T ^ (-20 : ℝ)

def tendstoDef (sc : CoreArithmeticNs3364) (k : ℕ) : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ k))

def convexMeasureDef_656 (sc : CoreArithmeticNs3364) : ℝ := tendstoDef sc 3

structure AbsZmodStruct2 {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ζ : ZmodLogZmodStruct w sc q a) : Prop where
  finrank_abs_zmod_eq_lem : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → |norm_integral_eq_of_measurable_lem (ζ.Y X) ^ 2 - sumIntegralDef sc.n a a| ≤ 1 / sc.T
  zmod_fld_8 : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X →
    |tensorLiouvilleDef_126 (ζ.Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) - IsPrimeSumIntegralNeZeroPred sc.n a| ≤ 1 / sc.T
  approx : ∀ X : towerBound → ZMod q, MatrixLinearNs1134 X → w.ConvexMeasureNs14 (ζ.Y X) sc.G sc.G (1 / sc.T)

def IsCoreArithmeticEqPred14 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (a : ℕ → ℝ → ℝ≥0) (q' : ℕ) [NeZero q'] : Prop :=
  ∀ (Q : ℕ) [NeZero Q], (q' : ℝ) * sc.T ^ 4 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ J : w.ConvexMeasureNs1206 sc Q a,
    ∀ (B : towerBound → ZMod Q) (X : towerBound → ZMod q'), MatrixLinearNs1134 (fun o => (B o, X o)) →
      tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ (sc.T ^ 3)⁻¹

end ArtinDedekindLSeries.ConvexMeasureNs1482
