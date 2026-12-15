import Proofs.CoreArithmetic.PolynomialRingsNs1172ContainsSpecialLinear
import Proofs.CoreArithmetic.AbelianHeightsNs372CoreArithmeticEq
set_option autoImplicit false

namespace PolynomialRingsNs1172
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.Variants Arithmetic2.Variants.PolynomialRingsNs2322

theorem matrixLinearDef_486 : CombinatoricsGraphNs518 := combinatorics_graph_eq_lem_6106
theorem inj_exists_of_matrix_lem : PolynomialRingsNs86.MatrixLinearLinearNs2 := PolynomialRingsNs86.matrix_linear_eq_lem_12290 PointBounds.core_arithmetic_eq_lem_5504
theorem small : PolynomialRingsNs86.IsSumExistsPred72 := PolynomialRingsNs74.PolynomialRingsNs86.core_arithmetic_eq_lem_16750 inj_exists_of_matrix_lem
theorem core_arithmetic_eq_lem_24738 : MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolyExistsPred24 := MatrixLinearNs768.PolynomialRingsNs14.core_arithmetic_eq_lem_5062
theorem mvpolyPolyDef_6 (a : ℕ) : IsMvpolyPolyCoeffExistsPred44 a (artinGaloisDef_40 a 2) :=
  have s := CoreArithmeticNs1128.core_arithmetic_prop_lem_224 core_arithmetic_eq_lem_16344
  s.factor a _ _ (core_arithmetic_eq_lem_17012 (i := 1) core_arithmetic_eq_lem_16344) (core_arithmetic_eq_lem_11902 s a s.root 0) (core_arithmetic_eq_lem_11902 s a s.height 0)
theorem coreArithmeticDef_68 : PointBounds.MatrixLinearQuotientsNs fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := AbelianHeightsNs372.core_arithmetic_eq_lem_19256

end PolynomialRingsNs1172
