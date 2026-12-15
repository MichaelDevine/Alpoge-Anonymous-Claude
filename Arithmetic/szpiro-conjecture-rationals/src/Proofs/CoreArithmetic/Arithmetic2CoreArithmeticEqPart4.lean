import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart6
import Proofs.AbelianHeights.PolynomialRingsNs1034Mono

namespace Arithmetic2

open V V.MatrixLinearNs1664 V.MatrixLinearNs1664.TensorLiouvilleTellNs V.MatrixLinearNs1664.WittSubspaceNs58 in
theorem V.core_arithmetic_eq_lem_22050 (d : ℕ) : IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C :=
  ArtinGaloisNs926 tensor_liouville_iff_of_ideal_lem.1 core_arithmetic_eq_lem_6184 ArtinGaloisNs60.sum_le_lem_1128 ArtinGaloisNs60.abelian_heights_eq_lem_1784 ArtinGaloisNs60.fin_place_eq_lem_34
    (matrix_linear_eq_lem_13486 tensor_liouville_iff_of_ideal_lem.1 core_arithmetic_eq_lem_6184 (matrix_linear_eq_lem_300 core_arithmetic_eq_lem_6184) (witt_subspace_eq_lem_672 finrank_lt_lem_104 core_arithmetic_eq_lem_6184)
      (polynomial_rings_eq_lem_3080 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400 tensor_liouville_iff_of_ideal_lem.2.1)
      (schemes_curves_eq_lem_232 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400 polynomial_rings_eq_lem_1882 MatrixLinearNs2526.core_arithmetic_eq_lem_308
        ArtinGaloisNs60.witt_subspace_le_lem_1142) (artin_galois_eq_lem_7082 CoreArithmeticNs144.core_arithmetic_eq_lem_11066.2)
      (witt_subspace_eq_lem_2934 core_arithmetic_eq_lem_6184 MatrixLinearNs2526.artin_galois_eq_lem_1400 (MatrixLinearNs12.core_arithmetic_eq_lem_20432 tensor_liouville_iff_of_ideal_lem.2.1)
        (MatrixLinearNs1664.core_arithmetic_eq_lem_2876 (V.core_arithmetic_prop_of_matrix_log_lem.mono (Set.subset_univ _))))
      (witt_subspace_eq_lem_1792 IsFinPlaceIdealAbsExistsPred combinatorics_graph_eq_zero_lem_638)) d

theorem core_arithmetic_eq_lem_24952 : WittSubspaceNs424.PolynomialRingsNs1034 := fun d => V.PolynomialRingsNs1034.mvpoly_poly_exists_lem_214 (V.core_arithmetic_eq_lem_22050 d)

end Arithmetic2
