import Proofs.MatrixLinear.AbelianHeightsNs16MatrixLinearMem
import Proofs.MatrixLinear.MatrixLinearNs1582MatrixLinearLt
import Proofs.MatrixLinear.MatrixLinearNs862MatrixLinearIff

set_option autoImplicit false
namespace MixedShimura.C
open PureShimura

theorem core_arithmetic_prop_lem_318 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (polynomial_rings_lt_lem_158 : IsMvpolyPolyMatrixExistsPred34) (emb : IsComplexAnalyticExistsPred32) (dom : MatrixLinearNs1186) (aut : IsArtinGaloisExistsPred448) (matrix_linear_eq_lem_5780 : IsComplexAnalyticIffPred12) (grp : IsMatrixLinearExistsPred648)
    (core_arithmetic_eq_lem_3772 : IsMatrixExistsPred140) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246) (mod : IsArtinGaloisIffPred40) (alg : IsMatrixLinearEqPred1630) (mvpolyPolyIdealDef_142 : IsAbsExistsPred20) (submodule_eq_lem_454 : IsCoreArithmeticEqPred1386) (S : WittSubspaceNs1120) (core_arithmetic_eq_lem_14846 : IsCoreArithmeticMemPred8 S) (zp : ZilberPink) :
    IsFinrankMemPred2 ∧ IsCardExistsPred64 ∧ IsMatrixLinearEqZeroPred46 :=
  have t := AbelianHeightsNs16.core_arithmetic_dvd_lem_44 a x.lv y.pd poly_exists_lem_24 l1 polynomial_rings_lt_lem_158 emb dom aut matrix_linear_eq_lem_5780 grp core_arithmetic_eq_lem_3772 polynomial_rings_eq_lem_776 (MatrixLinearNs862.matrix_linear_eq_lem_12080 a x y poly_exists_lem_24) mvpolyPolyIdealDef_142 submodule_eq_lem_454 MatrixLinearNs1582.matrix_linear_exists_lem_732 mod alg ⟨S, core_arithmetic_eq_lem_14846⟩
  ⟨t, MatrixLinearNs1582.artin_galois_exists_lem_268.1 zp, MatrixLinearNs1582.artin_galois_exists_lem_268.2 MatrixLinearNs1582.matrix_linear_exists_lem_732 t⟩

end MixedShimura.C
