import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem witt_subspace_eq_lem_1638 {G : Type*} [CommGroup G] (H U : Subgroup G) :
    (H ⊔ U).index * (H.subgroupOf U).index = H.index := by
  have h := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ U)
  rw [Subgroup.relIndex_sup_left] at h
  rw [mul_comm]
  exact h

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
