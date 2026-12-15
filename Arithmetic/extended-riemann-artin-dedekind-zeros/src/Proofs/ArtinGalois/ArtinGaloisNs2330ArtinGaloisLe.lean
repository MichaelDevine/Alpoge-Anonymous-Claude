module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.CoreArithmetic.ArtinGaloisNs748Abs84
public import Proofs.CoreArithmetic.ArtinGaloisNs748ClosedCoreArithmeticLe
public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmetic1458
public import Proofs.ArtinGalois.ArtinGaloisNs748ArtinGaloisEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs748CombinatoricsGraph552
public import Proofs.ArtinGalois.ArtinGaloisNs2330ConvexMeasureLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs2330

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748 ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2046 (h : Ext L) {y z : h.W.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hz : IsCardLePred12 z) {J : Finset CombinatoricsGraphNs16}
    (matrix_eq_zero_lem_168 : CoreArithmeticNs2236 J) (hzJ : ConvexMeasureConeNs26 J z) :
    -(norm_integral_eq_of_measurable_lem (absDef_564 y) * norm_integral_eq_of_measurable_lem z) ≤ tensorLiouvilleDef_126 ((injDef_80 h).φ y) z :=
  artin_galois_le_lem_1076 h matrix_eq_zero_lem_168 hzJ y

end ArtinDedekindLSeries.ArtinGaloisNs748.ArtinGaloisNs2330
