module

public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {K : Type} [Field K] (W : ConvexMeasureNs210 K)

def ideal_exists_lem (B : WittSubspaceNs122) (ϱ : ℝ≥0) (y : W.M.F) : W.M.F := (y ⊞₂ ϱ • B.top W) ⊞₂ ϱ • B.mvpoly_poly_eq_lem_14 W

end ArtinDedekindLSeries.ArtinGaloisNs38
