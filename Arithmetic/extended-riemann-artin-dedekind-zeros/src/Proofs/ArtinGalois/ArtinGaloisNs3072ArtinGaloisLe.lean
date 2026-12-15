module

public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}

theorem artin_galois_le_lem_3468 (S : ConvexMeasureIncNs h c p) (x y : h.W.M.F) : tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (S.zmodZmodDef x) (S.zmodZmodDef y) := by
  have hd := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 S x y
  have h0 : 0 ≤ dist (S.zmodZmodDef x) (S.zmodZmodDef y) := dist_nonneg
  have hsq : dist (S.zmodZmodDef x) (S.zmodZmodDef y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h0 hd 2
  simp only [tensorLiouvilleDef_126, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 S x, ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 S y]
  linarith

theorem artin_galois_le_lem_200 (S : ConvexMeasureIncNs h c p) (u v : h.W.M.F) :
    norm_integral_eq_of_measurable_lem u ^ 2 + tensorLiouvilleDef_126 u v ≤ tensorLiouvilleDef_126 (S.zmodZmodDef (u ⊞₂ v)) (S.zmodZmodDef u) := by
  have h1 := artin_galois_le_lem_3468 S (u ⊞₂ v) u
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500 (u ⊞₂ v) u, PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_2582] at h1
  exact h1

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3072

end
