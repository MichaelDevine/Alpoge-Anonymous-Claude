module
public import Proofs.CombinatoricsGraph.ArtinGaloisNs748CoreArithmeticCopy
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_2234 (h : Ext L) : CombinatoricsGraphStruct10 h.W := h.dense

def injDef_80 (h : Ext L) : ArtinDedekindLSeries.ArtinGaloisStruct10 h where
  φ := IsCombinatoricsGraphMemPred4 (artin_galois_eq_lem_2234 h)
  spec := combinatorics_graph_eq_lem_5772 (artin_galois_eq_lem_2234 h)

end ArtinDedekindLSeries.ArtinGaloisNs748
