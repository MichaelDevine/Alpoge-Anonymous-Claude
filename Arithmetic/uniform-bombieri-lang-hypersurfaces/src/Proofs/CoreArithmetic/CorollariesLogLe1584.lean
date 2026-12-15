module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem log_le_lem_1584 {K : Type} [Field K] [NumberField K] (x : K) : ht (x - 1728) ≤ ht x + Real.log 3456 := by
  have h1728 : ht (1728 : K) = Real.log 1728 := by
    have hc : (1728 : K) = ((1728 : ℤ) : K) := by norm_num
    rw [hc, log_abs_le_lem_132]
    norm_num
  have diff_on_diff_exists_lem_8 : Real.log 1728 + Real.log 2 = Real.log 3456 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  calc ht (x - 1728) ≤ ht x + ht (1728 : K) + Real.log 2 := abelian_heights_le_lem_870 x 1728
    _ = ht x + Real.log 3456 := by rw [h1728, add_assoc, diff_on_diff_exists_lem_8]

end Corollaries
