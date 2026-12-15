import Proofs.CoreArithmetic.XCoreArithmeticEqPart8
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.BCoreArithmeticExists
import Proofs.CoreArithmetic.XCoreArithmetic1584Part2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs1734.X
theorem core_arithmetic_eq_lem_11294 (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 7)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) IsCoreArithmeticExistsPred300 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( ideal_prime_lt_lem_2.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := artin_galois_eq_zero_lem_558 f; let ⟨v, u, t⟩ := B.matrix_linear_exists_of_matrix_lem_22 s f.2.1 (B.submodule_iff_of_lin_indep_lem.1 (B.core_arithmetic_mem_lem_974 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 m))
  ⟨v, B.core_arithmetic_le_lem_5466 combinatoricsGraphDef_234 e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩)
variable (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (w : IsNcardAbsExistsPred22)
include ty nat artinGaloisDef_1108 fb w
theorem core_arithmetic_eq_lem_4382 : IsIdealCoprimeIffPred := core_arithmetic_eq_lem_2518 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w)
theorem core_arithmetic_eq_lem_10998 (core_arithmetic_eq_lem_15832 : IsIdealMemPred16) : IsCoreArithmeticExistsPred260 → IsCoreArithmeticExistsPred36 → IsCoreArithmeticExistsPred192 := core_arithmetic_eq_lem_2966 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) (core_arithmetic_eq_lem_13124 w core_arithmetic_eq_lem_15832)
variable (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (matrix_linear_eq_lem_308 : IsIdealExistsPred24) (abs_lt_lem_178 : IsCoreArithmeticMemPred52)
include core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308 abs_lt_lem_178
variable (ArtinGaloisNs2444 : IsIdealCoprimeExistsPred6) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred) (den : IsCoreArithmeticExistsPred294)
include ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den
theorem core_arithmetic_eq_lem_7964 : IsCoprimeExistsPred → IsCoprimeExistsPred18 := core_arithmetic_eq_lem_23458 (core_arithmetic_eq_lem_22238 (core_arithmetic_eq_lem_11838 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den)
theorem core_arithmetic_eq_lem_8838 : IsCoprimeExistsPred → IsCoreArithmeticExistsPred260 → IsCoreArithmeticExistsPred36 → IsPrimeCoprimeAbsExistsPred2 → IsCoreArithmeticExistsPred246 := core_arithmetic_eq_lem_15064 (core_arithmetic_eq_lem_22238 (core_arithmetic_eq_lem_11838 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den)
theorem core_arithmetic_eq_lem_14886 (exs : IsCoprimeExistsPred) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred36) (core_arithmetic_eq_lem_15832 : IsIdealMemPred16) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) : IsCoreArithmeticExistsPred240 :=
  core_arithmetic_eq_lem_12356 (core_arithmetic_eq_lem_22238 (core_arithmetic_eq_lem_11838 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) core_arithmetic_eq_lem_3080 matrix_linear_eq_lem_308) abs_lt_lem_178 ArtinGaloisNs2444 witt_subspace_eq_lem_1904 den) exs core_arithmetic_eq_lem_1400 (core_arithmetic_eq_lem_13124 w core_arithmetic_eq_lem_15832) (core_arithmetic_eq_lem_12020 (ideal_eq_lem_218 ty nat artinGaloisDef_1108 fb w) aut) (core_arithmetic_eq_lem_11294 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234)
end PureShimura.CoreArithmeticNs1734.X
