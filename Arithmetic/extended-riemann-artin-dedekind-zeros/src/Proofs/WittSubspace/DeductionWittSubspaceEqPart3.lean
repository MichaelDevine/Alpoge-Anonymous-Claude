import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisGaloisPart2
import Proofs.ArtinGalois.DeductionProdMem16
import Proofs.WittSubspace.DeductionWittSubspaceNePart2
import Proofs.ZetaLSeries.DeductionDedekindZetaLog

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

theorem witt_subspace_eq_lem_1136 (hH : DiffNormStruct) : InfPlaceGaloisIdealStruct :=
  artin_galois_prop_of_galois_inj_lem fun K M _ _ _ _ _ _ ψ hψ =>
    artin_galois_prop_of_galois_inj_lem_2 hH witt_subspace_eq_lem_1018 (abs_eq_lem_444 hH) K M ψ hψ

end ArtinGaloisNs1706

end Deduction
