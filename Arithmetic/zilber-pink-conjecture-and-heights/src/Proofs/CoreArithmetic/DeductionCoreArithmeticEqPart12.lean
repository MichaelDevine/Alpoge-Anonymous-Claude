import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionGaloisFinrankLog
import Proofs.ArtinGalois.DeductionArtinGalois896
import Proofs.ArtinGalois.DeductionIdealNormIdealPart9

namespace Deduction

open NumberField IsDedekindDomain

theorem core_arithmetic_eq_lem_2580 (H : MatrixLinearNs104) : CoreArithmeticNs2984 2 := by
  have h := ConvexMeasureNs364.artin_galois_prop_lem_764 (le_refl (3 / 2 : ℝ))
    (ConvexMeasureNs364.artin_galois_prop_lem_896 H.core_arithmetic_eq_lem_20824 H.val_fld_3698 H.matrix_linear_exists_of_coprime_lem_4 H.order H.val_fld_330)
  norm_num at h
  exact h

end Deduction
