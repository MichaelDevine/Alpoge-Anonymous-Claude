import Proofs.CoreArithmetic.XCoreArithmetic1584
import Proofs.CoreArithmetic.BDetNeZero

set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs1734.X
theorem core_arithmetic_eq_lem_18448 (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : AbelianHeightsStruct196) (combinatoricsGraphDef_234 : CoreArithmeticNs3962) : PolynomialRingsNs1928 IsCoreArithmeticExistsPred300 := ideal_lt_lem_4.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := artin_galois_eq_zero_lem_558 f; let ⟨v, u, t⟩ := B.matrix_linear_exists_of_matrix_lem_22 s f.2.1 (B.submodule_iff_of_lin_indep_lem.1 (B.core_arithmetic_mem_lem_1298 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 m))
  ⟨v, B.polynomial_rings_le_lem_1670 combinatoricsGraphDef_234 e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩
variable (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (w : IsNcardAbsExistsPred22)
include ty nat artinGaloisDef_1108 fb w
theorem core_arithmetic_eq_lem_25696 : IsIdealCoprimeIffPred2 := matrix_linear_eq_lem_3976 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w)
theorem core_arithmetic_eq_lem_10184 : IsMvpolyPolySumExistsPred10 := matrix_linear_eq_of_mvpoly_poly_lem (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w)
theorem core_arithmetic_eq_lem_15644 (core_arithmetic_eq_lem_15832 : IsIdealMemPred14) : IsArtinGaloisExistsPred504 → IsCoreArithmeticExistsPred52 → IsMatrixLinearEqPred1208 := finrank_submodule_le_lem_2 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) (core_arithmetic_eq_lem_10180 w core_arithmetic_eq_lem_15832)
variable (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (matrix_linear_eq_lem_308 : IsIdealExistsPred44) (abs_lt_lem_178 : IsCoreArithmeticMemPred56)
include core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308 abs_lt_lem_178
theorem core_arithmetic_eq_lem_15442 : IsCoprimeMemPred := core_arithmetic_eq_lem_1000 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178
variable (ArtinGaloisNs2444 : IsIdealCoprimeExistsPred2) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred2) (den : IsCoreArithmeticExistsPred418)
include ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den
theorem core_arithmetic_eq_lem_25124 : IsCoprimeEqPred2 := core_arithmetic_exists_lem_616 (core_arithmetic_eq_lem_17826 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den)
theorem core_arithmetic_eq_lem_10548 : IsPolynomialRingsExistsPred184 → IsCoprimeExistsPred12 := core_arithmetic_exists_of_coprime_lem_16 (core_arithmetic_eq_lem_17826 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den)
theorem core_arithmetic_eq_lem_20122 : IsPolynomialRingsExistsPred184 → IsArtinGaloisExistsPred504 → IsCoreArithmeticExistsPred52 → IsMatrixLinearExistsPred648 → IsCoreArithmeticExistsPred446 := core_arithmetic_eq_lem_24166 (core_arithmetic_eq_lem_17826 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den)
theorem matrix_linear_eq_lem_6428 (exs : IsPolynomialRingsExistsPred184) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred52) (core_arithmetic_eq_lem_15832 : IsIdealMemPred14) (aut : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : AbelianHeightsStruct196) (combinatoricsGraphDef_234 : CoreArithmeticNs3962) : IsSurjExistsPred2 :=
  tow (core_arithmetic_eq_lem_17826 (core_arithmetic_eq_lem_20176 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den) exs core_arithmetic_eq_lem_1400 (core_arithmetic_eq_lem_10180 w core_arithmetic_eq_lem_15832) (artin_galois_exists_lem_598 (mvpolyPolyDef_32 ty nat artinGaloisDef_1108 fb w) aut) (core_arithmetic_eq_lem_18448 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234)

end PureShimura.CoreArithmeticNs1734.X
