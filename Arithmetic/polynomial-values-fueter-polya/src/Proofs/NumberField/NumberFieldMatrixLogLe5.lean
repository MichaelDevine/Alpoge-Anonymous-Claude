module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem log_le_of_number_field_lem_38 {K : Type} [Field K] [NumberField K] (x : K) : ht (x - 1728) ≤ ht x + Real.log 3456 := by
  have h1728 : ht (1728 : K) = Real.log 1728 := by
    have hc : (1728 : K) = ((1728 : ℤ) : K) := by norm_num
    rw [hc, log_lem_44]
    norm_num
  have aux_sym_5417 : Real.log 1728 + Real.log 2 = Real.log 3456 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  calc ht (x - 1728) ≤ ht x + ht (1728 : K) + Real.log 2 := log_le_lem_657 x 1728
    _ = ht x + Real.log 3456 := by rw [h1728, add_assoc, aux_sym_5417]

end AuxNs3019
