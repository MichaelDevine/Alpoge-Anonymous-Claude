module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_prop_lem_2254 {Γ : Type} [Fintype Γ] (c a b a' b' : ℝ≥0) (ha : c * a = a') (hb : c * b = b')
    (z : ConvexMeasureNs1988 w Γ) :
    MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 a) (ConvexMeasureNs1988.smul b z))) (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 a') (ConvexMeasureNs1988.smul b' z)) 0 := by
  intro X _
  subst ha hb
  simp only [ConvexMeasureNs1988.smul, PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, ConvexMeasureNs1988.coreArithmeticDef_2316]
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, smul_smul, smul_smul, dist_self]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838
