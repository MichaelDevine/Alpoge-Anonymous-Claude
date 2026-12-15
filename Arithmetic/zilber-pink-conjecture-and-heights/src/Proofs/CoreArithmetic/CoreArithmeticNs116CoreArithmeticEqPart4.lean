import Proofs.CoreArithmetic.SCoreArithmeticLe
import Proofs.ArtinGalois.ArtinGaloisNs618ArtinGaloisIff
import Proofs.ArtinGalois.ArtinGaloisNs1696Coeff22
import Proofs.ArtinGalois.ArtinGaloisNs470ArtinGaloisEq
import Proofs.MatrixLinear.SLieMatrixLinear1064

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.CoreArithmeticNs116

open TensorLiouvilleNs66.S

theorem core_arithmetic_eq_lem_15910 : TensorLiouvilleNs66.ComplexAnalyticStruct14 := by
  have h_eq_hyp_2290 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_4218
  have h_eq_hyp_7702 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_subset_lem_48
  have h_eq_hyp_1198 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_9940
  have h_eq_hyp_8854 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_6276
  have h_eq_hyp_5574 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_eq_lem_8470
  have h_eq_hyp_6740 := TensorLiouvilleNs66.S.ArtinGaloisNs618.mvpoly_poly_ideal_eq_lem_24
  have matrix_linear_le_lem_2464 := TensorLiouvilleNs66.S.artin_galois_eq_lem_1586
  have h_eq_hyp_9584 := TensorLiouvilleNs66.S.artin_galois_eq_lem_2342
  have h_eq_hyp_1554 := TensorLiouvilleNs66.S.artin_galois_eq_lem_1772
  have h_eq_hyp_8694 := TensorLiouvilleNs66.S.artin_galois_le_lem_1334
  have h_eq_hyp_940 := TensorLiouvilleNs66.S.artin_galois_eq_lem_1232
  have h_eq_hyp_2524 := TensorLiouvilleNs66.S.artin_galois_eq_lem_5686
  have h_eq_hyp_4652 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_eq_lem_2264
  have h_eq_hyp_4100 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_eq_lem_2724
  have h_eq_hyp_1804 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_le_lem_2598
  have h_eq_hyp_2884 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_exists_lem_960
  have h_eq_hyp_6648 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_eq_lem_8656 h_eq_hyp_2524 h_eq_hyp_5574
  have h_eq_hyp_9510 := TensorLiouvilleNs66.S.ArtinGaloisNs470.matrix_lt_lem_88
  have h_eq_hyp_5912 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_ne_zero_lem_760
  have h_eq_hyp_7704 := TensorLiouvilleNs66.S.ArtinGaloisNs470.matrix_det_eq_lem_166
  have h_eq_hyp_2572 := TensorLiouvilleNs66.S.ArtinGaloisNs470.matrix_lt_lem_140
  have h_eq_hyp_3910 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_ne_zero_lem_710
  have h_eq_hyp_1524 := TensorLiouvilleNs66.S.ArtinGaloisNs470.artin_galois_lt_lem_322
  have h_eq_hyp_6510 := TensorLiouvilleNs66.S.matrix_linear_eq_lem_4288 h_eq_hyp_1554 h_eq_hyp_9510 h_eq_hyp_1524
  have h_eq_hyp_596 := TensorLiouvilleNs66.S.submodule_matrix_eq_lem_20 h_eq_hyp_9510 h_eq_hyp_5912 h_eq_hyp_1524
  have h_eq_hyp_4960 := TensorLiouvilleNs66.S.matrix_linear_mem_lem_2006 h_eq_hyp_5912 h_eq_hyp_1524
  have h_eq_hyp_4656 := TensorLiouvilleNs66.S.matrix_linear_eq_lem_11700 h_eq_hyp_6510
  have witt_subspace_le_lem_560 := TensorLiouvilleNs66.S.matrix_linear_eq_lem_730 matrix_linear_le_lem_2464 h_eq_hyp_7704 h_eq_hyp_3910 h_eq_hyp_4960
  have core_arithmetic_eq_lem_5898 := TensorLiouvilleNs66.S.matrix_linear_eq_lem_5144
  have val_mem_lem_44 := TensorLiouvilleNs66.S.matrix_linear_eq_lem_462 matrix_linear_le_lem_2464 h_eq_hyp_7704 h_eq_hyp_2572 h_eq_hyp_3910
  exact TensorLiouvilleNs66.S.matrix_linear_eq_lem_704 h_eq_hyp_2290 h_eq_hyp_7702 h_eq_hyp_1198 h_eq_hyp_8854 h_eq_hyp_5574 h_eq_hyp_6740 matrix_linear_le_lem_2464 h_eq_hyp_9584 h_eq_hyp_1554 h_eq_hyp_8694 h_eq_hyp_940 h_eq_hyp_2524
    h_eq_hyp_4652 h_eq_hyp_4100 h_eq_hyp_1804 h_eq_hyp_2884 h_eq_hyp_6648 h_eq_hyp_9510 h_eq_hyp_5912 h_eq_hyp_7704 h_eq_hyp_2572 h_eq_hyp_3910 h_eq_hyp_1524 h_eq_hyp_6510 h_eq_hyp_596 h_eq_hyp_4960 h_eq_hyp_4656 witt_subspace_le_lem_560 core_arithmetic_eq_lem_5898 val_mem_lem_44

end TensorLiouvilleNs66.CoreArithmeticNs116
