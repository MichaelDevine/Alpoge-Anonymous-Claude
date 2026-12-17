import Proofs.Scheme.SchemeMvpolyPoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

structure AuxStruct271 : Prop where
  fld_2909 : aux_sym_9078.AuxNs382
  fld_34 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459
  fld_2665 : aux_sym_9078.aux_sym_6390
  fld_1449 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764
  fld_1460 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740
  fld_982 : aux_sym_9078.aux_sym_10416
  fld_2381 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162
  fld_1569 : aux_sym_9078.polyMatrixAevalDef_2
  fld_1570 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.polyMatrixAevalDef_2 → aux_sym_9078.AuxNs1054
  fld_1632 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.AuxNs1054 → aux_sym_9078.aux_sym_10759
  fld_269 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5713
  fld_361 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361
  fld_2429 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_11004
  fld_2486 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_5844
  fld_566 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.AuxNs1054 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs3133
  fld_33 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.AuxNs1054 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.auxDef_6035
  fld_1187 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.auxDef_6878
  fld_1077 : aux_sym_9078.AuxNs238
  fld_1231 : aux_sym_9078.AuxNs238 → aux_sym_9078.aux_sym_7370
  fld_2661 : aux_sym_9078.aux_sym_9301
  fld_569 : aux_sym_9078.AuxNs238 → aux_sym_9078.aux_sym_448
  fld_2829 : aux_sym_9078.AuxNs238 → aux_sym_9078.aux_sym_7370 → aux_sym_9078.aux_sym_9301 → aux_sym_9078.aux_sym_7618
  fld_2767 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.AuxNs238 → aux_sym_9078.aux_sym_9301 → aux_sym_9078.aux_sym_448 → aux_sym_9078.aux_sym_7618 → aux_sym_9078.auxDef_1901
  fld_2913 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_9301 → aux_sym_9078.aux_sym_448 → aux_sym_9078.aux_sym_7618 → aux_sym_9078.aux_sym_8303
  fld_500 : aux_sym_9078.aux_sym_6087
  fld_580 : aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.auxDef_1901 → aux_sym_9078.auxDef_4529
  fld_1645 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.AuxNs6806
  fld_1966 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_448 → aux_sym_9078.aux_sym_7618 → aux_sym_9078.AuxNs6806 → aux_sym_9078.auxDef_4529 → aux_sym_9078.auxDef_3095
  fld_556 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_6087 → aux_sym_9078.auxDef_3095 → aux_sym_9078.compactDef_3
  fld_922 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_6087 → aux_sym_9078.compactDef_3 → aux_sym_9078.auxDef_1449
  fld_246 : aux_sym_9078.auxDef_12978
  fld_1315 : aux_sym_9078.auxDef_12978 → aux_sym_9078.mvpolyIdealComplexDef_48
  fld_653 : aux_sym_9078.aux_sym_448 → aux_sym_9078.AuxNs76
  fld_2827 : aux_sym_9078.auxDef_369 → aux_sym_9078.auxDef_12687 → aux_sym_9078.AuxNs76 → aux_sym_9078.auxDef_1590
  fld_2545 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10
  fld_2725 : aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.AuxNs1054 → aux_sym_9078.aux_sym_8971
  fld_2638 : aux_sym_9078.aux_sym_705
  fld_1163 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.AuxNs3133 → aux_sym_9078.aux_sym_6087 → aux_sym_9078.auxDef_3095 → aux_sym_9078.aux_sym_10 → aux_sym_9078.aux_sym_8648
  fld_913 : aux_sym_9078.complexDerivDistDef_7
  fld_2984 : aux_sym_9078.complexDerivDistDef_7 → aux_sym_9078.aux_sym_5345
  fld_1564 : aux_sym_9078.aux_sym_10 → aux_sym_9078.AuxNs6134
  fld_552 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.aux_sym_10 → aux_sym_9078.aux_sym_8971 → aux_sym_9078.aux_sym_705 → aux_sym_9078.aux_sym_8648 → aux_sym_9078.aux_sym_5345 → aux_sym_9078.AuxNs6134 → aux_sym_9078.auxDef_10271
  fld_2643 : aux_sym_9078.aux_sym_8971 → aux_sym_9078.aux_sym_705 → aux_sym_9078.AuxNs6134 → aux_sym_9078.auxDef_10271 → aux_sym_9078.aux_sym_10471
  fld_668 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6087 → aux_sym_9078.aux_sym_10 → aux_sym_9078.aux_sym_672
  fld_751 : aux_sym_9078.mvpolyIdealComplexDef_48 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.compactDef_3 → aux_sym_9078.aux_sym_10 → aux_sym_9078.aux_sym_8971 → aux_sym_9078.aux_sym_10471 → aux_sym_9078.AuxNs6134 → aux_sym_9078.aux_sym_672 → aux_sym_9078.auxDef_10560
  fld_983 : aux_sym_9078.auxDef_12978 → aux_sym_9078.aux_sym_3867
  fld_678 : aux_sym_9078.F.auxDef_10148
  fld_796 : aux_sym_9078.F.auxDef_10148 → aux_sym_9078.F.AuxNs249
  fld_174 : aux_sym_9078.F.aux_sym_918
  fld_948 : aux_sym_9078.F.auxDef_11238
  fld_29 : aux_sym_9078.F.auxDef_11238 → aux_sym_9078.F.ringHomSubfieldComplexDef_3
  fld_1409 : aux_sym_9078.F.auxDef_11238 → aux_sym_9078.F.mvpolyIdealComplexDef_41
  fld_503 : aux_sym_9078.F.auxDef_10148 → aux_sym_9078.F.mvpolySubfieldComplexDef
  fld_2903 : aux_sym_9078.F.aux_sym_10678
  fld_1052 : aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs197
  fld_1073 : aux_sym_9078.F.aux_sym_10769
  fld_2236 : aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.subgroupComplexDef_8
  fld_2144 : aux_sym_9078.F.AuxNs452
  fld_2480 : aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323
  fld_253 : aux_sym_9078.F.aux_sym_5953
  fld_671 : aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_918 → aux_sym_9078.F.mvpolyIdealComplexDef_41 → aux_sym_9078.F.aux_sym_3199
  fld_691 : aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.aux_sym_10769 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320
  fld_2890 : aux_sym_9078.F.mvpolySubfieldComplexDef → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.F.aux_sym_918 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_2948
  fld_2328 : aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_2651
  fld_855 : aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_9809
  fld_2470 : aux_sym_9078.F.auxDef_11238 → aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.F.aux_sym_3199 → aux_sym_9078.F.aux_sym_7320 → aux_sym_9078.F.aux_sym_2948 → aux_sym_9078.F.aux_sym_2651 → aux_sym_9078.F.aux_sym_9809 → aux_sym_9078.F.auxDef_1729
  aux_sym_508 : aux_sym_9078.AuxNs459 → aux_sym_9078.complexSumDef_75
  fld_1834 : aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_229
  fld_194 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.aux_sym_10 → aux_sym_9078.aux_sym_8971 → aux_sym_9078.aux_sym_705 → aux_sym_9078.aux_sym_10471 → aux_sym_9078.AuxNs6134 → aux_sym_9078.aux_sym_3867 → aux_sym_9078.auxDef_10560 → aux_sym_9078.auxDef_229 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.auxDef_11124
  aux_sym_6947 : aux_sym_9078.AuxNs459 → aux_sym_9078.auxDef_5313 → aux_sym_9078.auxDef_798 → aux_sym_9078.AuxNs195
  aux_sym_1214 : aux_sym_9078.complexSumDef_75 → aux_sym_9078.auxDef_2370 → aux_sym_9078.AuxNs195 → aux_sym_9078.AuxNs335
  fld_2727 : aux_sym_9078.auxDef_11752
  fld_1900 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5713 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.AuxNs6806 → aux_sym_9078.auxDef_11752 → aux_sym_9078.aux_sym_2246
  aux_sym_5252 : aux_sym_9078.matrixDef_101
  aux_sym_6717 : aux_sym_9078.aux_sym_6390 → aux_sym_9078.matrixDef_101 → aux_sym_9078.aux_sym_6164
  aux_sym_6065 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.compactDef_3 → aux_sym_9078.aux_sym_10 → aux_sym_9078.ringHomComplexDef_24 → aux_sym_9078.complexSumDef_75 → aux_sym_9078.auxDef_11124 → aux_sym_9078.AuxNs335 → aux_sym_9078.F.aux_sym_10769 → aux_sym_9078.aux_sym_8862
  aux_sym_9464 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.AuxNs5713 → aux_sym_9078.AuxNs195 → aux_sym_9078.aux_sym_2246 → aux_sym_9078.matrixDef_101 → aux_sym_9078.aux_sym_6164 → aux_sym_9078.aux_sym_11020
  aux_sym_1351 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5713 → aux_sym_9078.auxDef_1449 → aux_sym_9078.aux_sym_10 → aux_sym_9078.ringHomComplexDef_24 → aux_sym_9078.auxDef_229 → aux_sym_9078.auxDef_11124 → aux_sym_9078.AuxNs335 → aux_sym_9078.aux_sym_8862 → aux_sym_9078.aux_sym_11020 → aux_sym_9078.F.aux_sym_10769 → aux_sym_9078.aux_sym_10324
  aux_sym_3704 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5713 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.compactDef_3 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_11124 → aux_sym_9078.AuxNs195 → aux_sym_9078.AuxNs335 → aux_sym_9078.aux_sym_6164 → aux_sym_9078.aux_sym_8862 → aux_sym_9078.aux_sym_10324 → aux_sym_9078.F.aux_sym_10769 → aux_sym_9078.aux_sym_6541
  aux_sym_7440 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5713 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.compactDef_3 → aux_sym_9078.AuxNs195 → aux_sym_9078.aux_sym_2246 → aux_sym_9078.aux_sym_6164 → aux_sym_9078.aux_sym_10324 → aux_sym_9078.aux_sym_2359
  aux_sym_2403 : aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.auxDef_798 → aux_sym_9078.AuxNs195 → aux_sym_9078.matrixDef_101 → aux_sym_9078.AuxNs4347
  aux_sym_6134 : aux_sym_9078.auxDef_1590 → aux_sym_9078.aux_sym_122 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5713 → aux_sym_9078.AuxNs5361 → aux_sym_9078.auxDef_6035 → aux_sym_9078.auxDef_6878 → aux_sym_9078.AuxNs195 → aux_sym_9078.aux_sym_6164 → aux_sym_9078.aux_sym_6541 → aux_sym_9078.aux_sym_2359 → aux_sym_9078.AuxNs4347 → aux_sym_9078.finrankDef_51
  fld_2270 : aux_sym_9078.auxDef_6878 → aux_sym_9078.complexSumDef_75 → aux_sym_9078.AuxNs4347 → aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.aux_sym_8380
  fld_2826 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_1764 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_11124 → aux_sym_9078.auxDef_4846
  fld_1325 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.auxDef_6035 → aux_sym_9078.auxDef_4529 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_11124 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.finrankDef_51 → aux_sym_9078.aux_sym_8380 → aux_sym_9078.auxDef_4846 → aux_sym_9078.aux_sym_6951
  fld_822 : aux_sym_9078.auxDef_6107
  fld_2297 : aux_sym_9078.aux_sym_2976
  fld_1533 : aux_sym_9078.auxDef_6107 → aux_sym_9078.aux_sym_2976 → aux_sym_9078.aux_sym_5722
  fld_1351 : aux_sym_9078.AuxNs382 → aux_sym_9078.aux_sym_6390 → aux_sym_9078.aux_sym_3740 → aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.AuxNs5361 → aux_sym_9078.complex_aux_4
  fld_2597 : aux_sym_9078.aux_sym_10416 → aux_sym_9078.aux_sym_5162 → aux_sym_9078.AuxNs1054 → aux_sym_9078.aux_sym_5722 → aux_sym_9078.aux_sym_2976 → aux_sym_9078.complex_aux_4 → aux_sym_9078.AuxNs475
  fld_759 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_229 → aux_sym_9078.auxDef_11124 → aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.auxDef_4846 → aux_sym_9078.AuxNs475 → aux_sym_9078.aux_sym_1183
  fld_1567 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_10 → aux_sym_9078.F.aux_sym_10769 → aux_sym_9078.auxDef_4846 → aux_sym_9078.aux_sym_6445
  fld_762 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10759 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_11004 → aux_sym_9078.aux_sym_5844 → aux_sym_9078.auxDef_1901 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_4846 → aux_sym_9078.aux_sym_1183 → aux_sym_9078.aux_sym_6445 → aux_sym_9078.aux_sym_3388
  fld_1190 : aux_sym_9078.matrixNormDef
  fld_486 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6087 → aux_sym_9078.aux_sym_10 → aux_sym_9078.matrixNormDef → aux_sym_9078.mvpolySubgroupComplexDef_13
  fld_867 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_10560 → aux_sym_9078.complexDef_527
  fld_2896 : aux_sym_9078.AuxNs459 → aux_sym_9078.auxDef_12942
  fld_481 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.mvpolySubgroupComplexDef_13 → aux_sym_9078.complexDef_527 → aux_sym_9078.auxDef_12942 → aux_sym_9078.subgroupDef_25
  fld_2828 : aux_sym_9078.AuxNs382 → aux_sym_9078.AuxNs459 → aux_sym_9078.AuxNs5361 → aux_sym_9078.aux_sym_10 → aux_sym_9078.auxDef_229 → aux_sym_9078.auxDef_11124 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs197 → aux_sym_9078.F.subgroupComplexDef_8 → aux_sym_9078.auxDef_4846 → aux_sym_9078.subgroupDef_25 → aux_sym_9078.subgroupDef_58

structure AuxNs6594 : Prop where
  fld_267 : aux_sym_9078.AuxNs382
  fld_1768 : aux_sym_9078.AuxNs459
  fld_2292 : aux_sym_9078.aux_sym_6390
  fld_1852 : aux_sym_9078.aux_sym_1764
  fld_547 : aux_sym_9078.aux_sym_3740
  fld_1845 : aux_sym_9078.aux_sym_10416
  fld_255 : aux_sym_9078.aux_sym_5162
  fld_1849 : aux_sym_9078.polyMatrixAevalDef_2
  fld_1673 : aux_sym_9078.AuxNs1054
  fld_700 : aux_sym_9078.aux_sym_10759
  fld_1230 : aux_sym_9078.AuxNs5713
  fld_2942 : aux_sym_9078.AuxNs5361
  fld_2676 : aux_sym_9078.aux_sym_11004
  fld_1933 : aux_sym_9078.aux_sym_5844
  fld_2111 : aux_sym_9078.AuxNs3133
  fld_384 : aux_sym_9078.auxDef_6035
  fld_1581 : aux_sym_9078.auxDef_6878
  fld_2472 : aux_sym_9078.AuxNs238
  fld_2314 : aux_sym_9078.aux_sym_7370
  fld_92 : aux_sym_9078.aux_sym_9301
  fld_1888 : aux_sym_9078.aux_sym_448
  fld_2120 : aux_sym_9078.aux_sym_7618
  fld_2127 : aux_sym_9078.auxDef_1901
  fld_2659 : aux_sym_9078.aux_sym_8303
  fld_268 : aux_sym_9078.aux_sym_6087
  fld_2595 : aux_sym_9078.auxDef_4529
  fld_517 : aux_sym_9078.AuxNs6806
  fld_2083 : aux_sym_9078.auxDef_3095
  fld_2503 : aux_sym_9078.compactDef_3
  fld_1042 : aux_sym_9078.auxDef_1449
  fld_161 : aux_sym_9078.auxDef_12978
  fld_1734 : aux_sym_9078.mvpolyIdealComplexDef_48
  fld_2734 : aux_sym_9078.AuxNs76
  fld_2039 : aux_sym_9078.auxDef_1590
  fld_1605 : aux_sym_9078.aux_sym_10
  fld_1816 : aux_sym_9078.aux_sym_8971
  fld_1347 : aux_sym_9078.aux_sym_705
  fld_63 : aux_sym_9078.aux_sym_8648
  fld_896 : aux_sym_9078.complexDerivDistDef_7
  fld_2750 : aux_sym_9078.aux_sym_5345
  fld_431 : aux_sym_9078.AuxNs6134
  fld_2309 : aux_sym_9078.auxDef_10271
  fld_222 : aux_sym_9078.aux_sym_10471
  fld_2362 : aux_sym_9078.aux_sym_672
  fld_2121 : aux_sym_9078.auxDef_10560
  fld_1867 : aux_sym_9078.aux_sym_3867
  fld_216 : aux_sym_9078.F.auxDef_10148
  fld_917 : aux_sym_9078.F.AuxNs249
  aux_sym_1201 : aux_sym_9078.F.aux_sym_918
  fld_1436 : aux_sym_9078.F.auxDef_11238
  fld_2850 : aux_sym_9078.F.ringHomSubfieldComplexDef_3
  fld_1575 : aux_sym_9078.F.mvpolyIdealComplexDef_41
  fld_2587 : aux_sym_9078.F.mvpolySubfieldComplexDef
  fld_1254 : aux_sym_9078.F.aux_sym_10678
  fld_476 : aux_sym_9078.F.AuxNs197
  aux_sym_1742 : aux_sym_9078.F.aux_sym_10769
  fld_2446 : aux_sym_9078.F.subgroupComplexDef_8
  fld_710 : aux_sym_9078.F.AuxNs452
  fld_1818 : aux_sym_9078.F.aux_sym_8323
  fld_560 : aux_sym_9078.F.aux_sym_5953
  fld_1557 : aux_sym_9078.F.aux_sym_3199
  fld_2746 : aux_sym_9078.F.aux_sym_7320
  fld_2768 : aux_sym_9078.F.aux_sym_2948
  fld_1416 : aux_sym_9078.F.aux_sym_2651
  fld_1965 : aux_sym_9078.F.aux_sym_9809
  fld_2116 : aux_sym_9078.F.auxDef_1729
  fld_1296 : aux_sym_9078.complexSumDef_75
  fld_1549 : aux_sym_9078.auxDef_229
  fld_2528 : aux_sym_9078.auxDef_11124
  fld_1651 : aux_sym_9078.AuxNs195
  fld_480 : aux_sym_9078.AuxNs335
  fld_1457 : aux_sym_9078.auxDef_11752
  fld_2217 : aux_sym_9078.aux_sym_2246
  fld_874 : aux_sym_9078.matrixDef_101
  fld_519 : aux_sym_9078.aux_sym_6164
  fld_2508 : aux_sym_9078.aux_sym_8862
  fld_1614 : aux_sym_9078.aux_sym_11020
  fld_2020 : aux_sym_9078.aux_sym_10324
  fld_2158 : aux_sym_9078.aux_sym_6541
  fld_942 : aux_sym_9078.aux_sym_2359
  fld_586 : aux_sym_9078.AuxNs4347
  aux_sym_8477 : aux_sym_9078.aux_sym_8380
  fld_2350 : aux_sym_9078.auxDef_4846
  fld_2107 : aux_sym_9078.auxDef_6107
  fld_1842 : aux_sym_9078.aux_sym_2976
  fld_993 : aux_sym_9078.aux_sym_5722
  fld_2113 : aux_sym_9078.complex_aux_4
  fld_1312 : aux_sym_9078.AuxNs475
  fld_1452 : aux_sym_9078.aux_sym_1183
  fld_858 : aux_sym_9078.aux_sym_6445
  fld_2384 : aux_sym_9078.aux_sym_3388
  fld_1586 : aux_sym_9078.matrixNormDef
  fld_245 : aux_sym_9078.mvpolySubgroupComplexDef_13
  fld_2976 : aux_sym_9078.complexDef_527
  fld_860 : aux_sym_9078.auxDef_12942
  fld_2251 : aux_sym_9078.subgroupDef_25
  fld_334 : aux_sym_9078.subgroupDef_58

theorem aux_lem_32410 (o : AuxStruct271) (aux_sym_6730 : auxDef_369) (aux_sym_5178 : auxDef_12687) (h_step_18348 : auxDef_5313) (aux_sym_9185 : auxDef_798) (aux_sym_5366 : ringHomComplexDef_24) (h_step_49757 : auxDef_2370) :
    AuxNs6594 :=
  have aux_sym_9303 : aux_sym_9078.AuxNs382 := o.fld_2909
  have hL2 : aux_sym_9078.AuxNs459 := o.fld_34 aux_sym_9303
  have aux_sym_7299 : aux_sym_9078.aux_sym_6390 := o.fld_2665
  have aux_sym_2854 : aux_sym_9078.aux_sym_1764 := o.fld_1449 aux_sym_9303 aux_sym_7299
  have aux_sym_3885 : aux_sym_9078.aux_sym_3740 := o.fld_1460 aux_sym_9303 aux_sym_7299
  have aux_sym_4302 : aux_sym_9078.aux_sym_10416 := o.fld_982
  have aux_sym_6505 : aux_sym_9078.aux_sym_5162 := o.fld_2381 aux_sym_9303 aux_sym_7299 aux_sym_3885 aux_sym_4302
  have h_step_2020 : aux_sym_9078.polyMatrixAevalDef_2 := o.fld_1569
  have aux_sym_7802 : aux_sym_9078.AuxNs1054 := o.fld_1570 aux_sym_9303 aux_sym_7299 aux_sym_3885 aux_sym_4302 aux_sym_6505 h_step_2020
  have aux_sym_9456 : aux_sym_9078.aux_sym_10759 := o.fld_1632 aux_sym_9303 aux_sym_7299 aux_sym_3885 aux_sym_4302 aux_sym_6505 aux_sym_7802
  have aux_sym_6765 : aux_sym_9078.AuxNs5713 := o.fld_269 aux_sym_9303 aux_sym_7299 aux_sym_2854 aux_sym_3885 aux_sym_9456
  have aux_sym_7102 : aux_sym_9078.AuxNs5361 := o.fld_361 aux_sym_9303 aux_sym_7299 aux_sym_2854 aux_sym_3885 aux_sym_6505 aux_sym_9456
  have aux_sym_9280 : aux_sym_9078.aux_sym_11004 := o.fld_2429 aux_sym_9303 hL2 aux_sym_7299 aux_sym_2854
  have h_step_21490 : aux_sym_9078.aux_sym_5844 := o.fld_2486 aux_sym_9303 aux_sym_7299 aux_sym_3885 aux_sym_7102
  have h_step_29828 : aux_sym_9078.AuxNs3133 := o.fld_566 aux_sym_9303 hL2 aux_sym_7299 aux_sym_4302 aux_sym_6505 aux_sym_7802 aux_sym_9456
  have h_step_55726 : aux_sym_9078.auxDef_6035 := o.fld_33 aux_sym_9303 aux_sym_7299 aux_sym_2854 aux_sym_3885 aux_sym_4302 aux_sym_6505 aux_sym_7802 aux_sym_9456 aux_sym_7102
  have h_step_43050 : aux_sym_9078.auxDef_6878 := o.fld_1187 aux_sym_9303 aux_sym_7299 aux_sym_2854 aux_sym_6505 aux_sym_9456 aux_sym_7102
  have hS1 : aux_sym_9078.AuxNs238 := o.fld_1077
  have hS2 : aux_sym_9078.aux_sym_7370 := o.fld_1231 hS1
  have aux_sym_6639 : aux_sym_9078.aux_sym_9301 := o.fld_2661
  have aux_sym_2784 : aux_sym_9078.aux_sym_448 := o.fld_569 hS1
  have aux_sym_4548 : aux_sym_9078.aux_sym_7618 := o.fld_2829 hS1 hS2 aux_sym_6639
  have aux_sym_6051 : aux_sym_9078.auxDef_1901 := o.fld_2767 aux_sym_9303 aux_sym_7299 aux_sym_3885 hS1 aux_sym_6639 aux_sym_2784 aux_sym_4548
  have h_step_12023 : aux_sym_9078.aux_sym_8303 := o.fld_2913 aux_sym_9303 hL2 aux_sym_6639 aux_sym_2784 aux_sym_4548
  have h_step_6398 : aux_sym_9078.aux_sym_6087 := o.fld_500
  have h_step_6705 : aux_sym_9078.auxDef_4529 := o.fld_580 aux_sym_7299 aux_sym_3885 aux_sym_6051
  have aux_sym_5782 : aux_sym_9078.AuxNs6806 := o.fld_1645 aux_sym_9303 aux_sym_7299
  have h_step_6480 : aux_sym_9078.auxDef_3095 := o.fld_1966 aux_sym_9303 hL2 aux_sym_7299 aux_sym_2854 aux_sym_3885 aux_sym_9456 aux_sym_9280 aux_sym_2784 aux_sym_4548 aux_sym_5782 h_step_6705
  have h_step_3493 : aux_sym_9078.compactDef_3 := o.fld_556 hL2 aux_sym_9456 aux_sym_9280 h_step_6398 h_step_6480
  have h_step_16536 : aux_sym_9078.auxDef_1449 := o.fld_922 hL2 aux_sym_9456 aux_sym_9280 h_step_6398 h_step_3493
  have aux_sym_8933 : aux_sym_9078.auxDef_12978 := o.fld_246
  have aux_sym_2373 : aux_sym_9078.mvpolyIdealComplexDef_48 := o.fld_1315 aux_sym_8933
  have hA1 : aux_sym_9078.AuxNs76 := o.fld_653 aux_sym_2784
  have h_step_23277 : aux_sym_9078.auxDef_1590 := o.fld_2827 aux_sym_6730 aux_sym_5178 hA1
  have hA2 : aux_sym_9078.aux_sym_10 := o.fld_2545 hL2
  have aux_sym_5044 : aux_sym_9078.aux_sym_8971 := o.fld_2725 aux_sym_4302 aux_sym_6505 aux_sym_7802
  have aux_sym_9466 : aux_sym_9078.aux_sym_705 := o.fld_2638
  have aux_sym_1810 : aux_sym_9078.aux_sym_8648 := o.fld_1163 hL2 aux_sym_9456 aux_sym_9280 h_step_29828 h_step_6398 h_step_6480 hA2
  have h_step_55346 : aux_sym_9078.complexDerivDistDef_7 := o.fld_913
  have h_step_55556 : aux_sym_9078.aux_sym_5345 := o.fld_2984 h_step_55346
  have h_step_45589 : aux_sym_9078.AuxNs6134 := o.fld_1564 hA2
  have h_step_46821 : aux_sym_9078.auxDef_10271 := o.fld_552 hL2 aux_sym_9456 hA2 aux_sym_5044 aux_sym_9466 aux_sym_1810 h_step_55556 h_step_45589
  have h_step_15758 : aux_sym_9078.aux_sym_10471 := o.fld_2643 aux_sym_5044 aux_sym_9466 h_step_45589 h_step_46821
  have h_step_30684 : aux_sym_9078.aux_sym_672 := o.fld_668 hL2 h_step_6398 hA2
  have h_step_40927 : aux_sym_9078.auxDef_10560 := o.fld_751 aux_sym_2373 hL2 aux_sym_9456 h_step_3493 hA2 aux_sym_5044 h_step_15758 h_step_45589 h_step_30684
  have h_step_31903 : aux_sym_9078.aux_sym_3867 := o.fld_983 aux_sym_8933
  have h_step_20592 : aux_sym_9078.F.auxDef_10148 := o.fld_678
  have hK1 : aux_sym_9078.F.AuxNs249 := o.fld_796 h_step_20592
  have hP1 : aux_sym_9078.F.aux_sym_918 := o.fld_174
  have h_step_8643 : aux_sym_9078.F.auxDef_11238 := o.fld_948
  have h_step_257 : aux_sym_9078.F.ringHomSubfieldComplexDef_3 := o.fld_29 h_step_8643
  have h_step_39177 : aux_sym_9078.F.mvpolyIdealComplexDef_41 := o.fld_1409 h_step_8643
  have h_step_48300 : aux_sym_9078.F.mvpolySubfieldComplexDef := o.fld_503 h_step_20592
  have hN1 : aux_sym_9078.F.aux_sym_10678 := o.fld_2903
  have hN2 : aux_sym_9078.F.AuxNs197 := o.fld_1052 hN1
  have hTR : aux_sym_9078.F.aux_sym_10769 := o.fld_1073
  have h_step_15465 : aux_sym_9078.F.subgroupComplexDef_8 := o.fld_2236 hN1
  have hK2 : aux_sym_9078.F.AuxNs452 := o.fld_2144
  have h_step_11496 : aux_sym_9078.F.aux_sym_8323 := o.fld_2480 hK1 hK2
  have h_step_2971 : aux_sym_9078.F.aux_sym_5953 := o.fld_253
  have hP2 : aux_sym_9078.F.aux_sym_3199 := o.fld_671 hK1 hK2 h_step_11496 hP1 h_step_39177
  have h_step_9506 : aux_sym_9078.F.aux_sym_7320 := o.fld_691 hN1 hTR h_step_11496 h_step_2971 hP2
  have h_step_20804 : aux_sym_9078.F.aux_sym_2948 := o.fld_2890 h_step_48300 hK2 h_step_2971 hP1 hP2 h_step_9506
  have h_step_25930 : aux_sym_9078.F.aux_sym_2651 := o.fld_2328 h_step_257 h_step_9506
  have h_step_15482 : aux_sym_9078.F.aux_sym_9809 := o.fld_855 hN1 hK1 hK2 h_step_11496 hP2 h_step_9506
  have h_step_39437 : aux_sym_9078.F.auxDef_1729 := o.fld_2470 h_step_8643 h_step_257 hN1 hK1 hK2 h_step_11496 h_step_2971 hP2 h_step_9506 h_step_20804 h_step_25930 h_step_15482
  have h_step_16515 : aux_sym_9078.complexSumDef_75 := o.aux_sym_508 hL2
  have aux_sym_4840 : aux_sym_9078.auxDef_229 := o.fld_1834 hA2
  have h_step_54482 : aux_sym_9078.auxDef_11124 := o.fld_194 hL2 aux_sym_9456 hA2 aux_sym_5044 aux_sym_9466 h_step_15758 h_step_45589 h_step_31903 h_step_40927 aux_sym_4840 hK1 hK2 h_step_11496
  have aux_sym_9176 : aux_sym_9078.AuxNs195 := o.aux_sym_6947 hL2 h_step_18348 aux_sym_9185
  have aux_sym_9197 : aux_sym_9078.AuxNs335 := o.aux_sym_1214 h_step_16515 h_step_49757 aux_sym_9176
  have aux_sym_6985 : aux_sym_9078.auxDef_11752 := o.fld_2727
  have aux_sym_2752 : aux_sym_9078.aux_sym_2246 := o.fld_1900 aux_sym_9303 hL2 aux_sym_7299 aux_sym_9456 aux_sym_6765 aux_sym_9280 aux_sym_5782 aux_sym_6985
  have h_step_54983 : aux_sym_9078.matrixDef_101 := o.aux_sym_5252
  have aux_sym_2909 : aux_sym_9078.aux_sym_6164 := o.aux_sym_6717 aux_sym_7299 h_step_54983
  have aux_sym_8179 : aux_sym_9078.aux_sym_8862 := o.aux_sym_6065 hL2 aux_sym_9280 h_step_3493 hA2 aux_sym_5366 h_step_16515 h_step_54482 aux_sym_9197 hTR
  have aux_sym_6041 : aux_sym_9078.aux_sym_11020 := o.aux_sym_9464 hL2 aux_sym_7299 aux_sym_2854 aux_sym_3885 aux_sym_6765 aux_sym_9176 aux_sym_2752 h_step_54983 aux_sym_2909
  have h_step_17493 : aux_sym_9078.aux_sym_10324 := o.aux_sym_1351 hL2 aux_sym_9456 aux_sym_6765 h_step_16536 hA2 aux_sym_5366 aux_sym_4840 h_step_54482 aux_sym_9197 aux_sym_8179 aux_sym_6041 hTR
  have h_step_48365 : aux_sym_9078.aux_sym_6541 := o.aux_sym_3704 hL2 aux_sym_9456 aux_sym_6765 aux_sym_9280 h_step_3493 hA2 h_step_54482 aux_sym_9176 aux_sym_9197 aux_sym_2909 aux_sym_8179 h_step_17493 hTR
  have h_step_3777 : aux_sym_9078.aux_sym_2359 := o.aux_sym_7440 hL2 aux_sym_9456 aux_sym_6765 aux_sym_9280 h_step_3493 aux_sym_9176 aux_sym_2752 aux_sym_2909 h_step_17493
  have h_step_10707 : aux_sym_9078.AuxNs4347 := o.aux_sym_2403 aux_sym_7299 aux_sym_2854 aux_sym_9185 aux_sym_9176 h_step_54983
  have aux_sym_4786 : aux_sym_9078.aux_sym_8380 := o.fld_2270 h_step_43050 h_step_16515 h_step_10707 h_step_257
  have h_step_8688 : aux_sym_9078.auxDef_4846 := o.fld_2826 hL2 aux_sym_2854 aux_sym_9456 aux_sym_7102 aux_sym_9280 hA2 h_step_54482
  have h_step_51733 : aux_sym_9078.auxDef_6107 := o.fld_822
  have h_step_36829 : aux_sym_9078.aux_sym_2976 := o.fld_2297
  have h_step_49062 : aux_sym_9078.aux_sym_5722 := o.fld_1533 h_step_51733 h_step_36829
  have h_step_3915 : aux_sym_9078.complex_aux_4 := o.fld_1351 aux_sym_9303 aux_sym_7299 aux_sym_3885 aux_sym_4302 aux_sym_6505 aux_sym_7102
  have aux_sym_9572 : aux_sym_9078.AuxNs475 := o.fld_2597 aux_sym_4302 aux_sym_6505 aux_sym_7802 h_step_49062 h_step_36829 h_step_3915
  have aux_sym_10464 : aux_sym_9078.aux_sym_1183 := o.fld_759 hL2 aux_sym_9456 aux_sym_7102 hA2 aux_sym_4840 h_step_54482 hK1 hK2 h_step_11496 hN1 h_step_8688 aux_sym_9572
  have aux_sym_9278 : aux_sym_9078.aux_sym_6445 := o.fld_1567 hL2 aux_sym_9280 hA2 hTR h_step_8688
  have aux_sym_2708 : aux_sym_9078.aux_sym_3388 := o.fld_762 hL2 aux_sym_9456 aux_sym_7102 aux_sym_9280 h_step_21490 aux_sym_6051 hA2 h_step_8688 aux_sym_10464 aux_sym_9278
  have h_step_19113 : aux_sym_9078.matrixNormDef := o.fld_1190
  have h_step_18099 : aux_sym_9078.mvpolySubgroupComplexDef_13 := o.fld_486 hL2 h_step_6398 hA2 h_step_19113
  have h_step_16504 : aux_sym_9078.complexDef_527 := o.fld_867 aux_sym_9303 aux_sym_7102 hA2 h_step_40927
  have h_step_7516 : aux_sym_9078.auxDef_12942 := o.fld_2896 hL2
  have h_step_12738 : aux_sym_9078.subgroupDef_25 := o.fld_481 hL2 hA2 h_step_2971 h_step_18099 h_step_16504 h_step_7516
  have h_step_38159 : aux_sym_9078.subgroupDef_58 := o.fld_2828 aux_sym_9303 hL2 aux_sym_7102 hA2 aux_sym_4840 h_step_54482 h_step_11496 hN1 hN2 h_step_15465 h_step_8688 h_step_12738
  ⟨aux_sym_9303, hL2, aux_sym_7299, aux_sym_2854, aux_sym_3885, aux_sym_4302, aux_sym_6505, h_step_2020, aux_sym_7802, aux_sym_9456, aux_sym_6765, aux_sym_7102,
   aux_sym_9280, h_step_21490, h_step_29828, h_step_55726, h_step_43050, hS1, hS2, aux_sym_6639, aux_sym_2784, aux_sym_4548, aux_sym_6051, h_step_12023,
   h_step_6398, h_step_6705, aux_sym_5782, h_step_6480, h_step_3493, h_step_16536, aux_sym_8933, aux_sym_2373, hA1, h_step_23277, hA2, aux_sym_5044,
   aux_sym_9466, aux_sym_1810, h_step_55346, h_step_55556, h_step_45589, h_step_46821, h_step_15758, h_step_30684, h_step_40927, h_step_31903, h_step_20592, hK1,
   hP1, h_step_8643, h_step_257, h_step_39177, h_step_48300, hN1, hN2, hTR, h_step_15465, hK2, h_step_11496, h_step_2971,
   hP2, h_step_9506, h_step_20804, h_step_25930, h_step_15482, h_step_39437, h_step_16515, aux_sym_4840, h_step_54482, aux_sym_9176, aux_sym_9197, aux_sym_6985,
   aux_sym_2752, h_step_54983, aux_sym_2909, aux_sym_8179, aux_sym_6041, h_step_17493, h_step_48365, h_step_3777, h_step_10707, aux_sym_4786, h_step_8688, h_step_51733,
   h_step_36829, h_step_49062, h_step_3915, aux_sym_9572, aux_sym_10464, aux_sym_9278, aux_sym_2708, h_step_19113, h_step_18099, h_step_16504, h_step_7516, h_step_12738,
   h_step_38159⟩

theorem AuxNs6594.aux_sym_299 (f : AuxNs6594) : auxDef_9491 := aux_decl_490 f.fld_2039 f.fld_2528
theorem AuxNs6594.conj (f : AuxNs6594) (o : AuxStruct271) (h_step_10666 : aux_sym_122) : finrankDef_51 :=
  o.aux_sym_6134 f.fld_2039 h_step_10666 f.fld_1852 f.fld_700 f.fld_1230 f.fld_2942 f.fld_384 f.fld_1581 f.fld_1651 f.fld_519 f.fld_2158 f.fld_942 f.fld_586

theorem aux_sym_288 (o : AuxStruct271) (aux_sym_6730 : auxDef_369) (aux_sym_5178 : auxDef_12687) (h1 : auxDef_7294) (h2 : auxDef_5313) (h3 : auxDef_798) (h4 : ringHomComplexDef_24)
    (h5 : auxDef_2370) (h_step_10666 : AuxNs6594 → aux_sym_122) (h_step_109 : AuxNs6594 → aux_sym_5475) (hC : AuxNs6594 → auxDef_9522) (hX : AuxNs6594 → finrankDef_51 → aux_sym_7375) :
    auxDef_11364 :=
  have f := aux_lem_32410 o aux_sym_6730 aux_sym_5178 h2 h3 h4 h5
  have hc := f.conj o (h_step_10666 f)
  aux_lem_29753 aux_sym_5178 f.fld_2039 h1 (h_step_109 f) (hC f) (hX f hc) f.fld_1549 f.fld_2350
    (o.fld_1325 f.fld_267 f.fld_1768 f.fld_700 f.fld_2942 f.fld_2676 f.fld_384 f.fld_2595 f.fld_1605 f.fld_2528 f.fld_560 hc f.aux_sym_8477 f.fld_2350)
    f.fld_2384 f.fld_2746 f.fld_2116 f.fld_334

end aux_sym_9078
