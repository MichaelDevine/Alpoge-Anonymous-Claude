module
public import Proofs.AbelianHeights.ConvexMeasureNs62Sum532
import Proofs.AbelianHeights.CorollariesDeriv2
import Proofs.AbelianHeights.CorollariesComplexAnalyticEq
import Proofs.AbelianHeights.CorollariesAbelianHeightsMemPart3
import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem deriv_eq_lem_246 (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (coeff_ne_zero_of_val_lem : L.weierstrassP z ≠ L.weierstrassP t) :
    L.weierstrassP (z - t) - L.weierstrassP t =
      (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / (4 * (L.weierstrassP z - L.weierstrassP t)) +
        L.derivWeierstrassP z * L.derivWeierstrassP t /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) := by
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [PeriodPair.weierstrassP_neg]
  have matrix_linear_le_lem_250 := abelian_heights_eq_lem_2788 deriv_eq_lem_500 deriv_eq_lem_562
    abelian_heights_mem_lem_138 L z (-t) hz hmt hne'
  rw [← sub_eq_add_neg] at matrix_linear_le_lem_250
  rw [matrix_linear_le_lem_250, derivDef_72, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
  have hd : L.weierstrassP z - L.weierstrassP t ≠ 0 := sub_ne_zero.mpr coeff_ne_zero_of_val_lem
  have hz2 := L.derivWeierstrassP_sq z hz
  have polynomial_rings_eq_lem_2624 := L.derivWeierstrassP_sq t ht
  field_simp
  linear_combination (2 : ℂ) * (hz2 + polynomial_rings_eq_lem_2624)

end Corollaries.ConvexMeasureNs62
