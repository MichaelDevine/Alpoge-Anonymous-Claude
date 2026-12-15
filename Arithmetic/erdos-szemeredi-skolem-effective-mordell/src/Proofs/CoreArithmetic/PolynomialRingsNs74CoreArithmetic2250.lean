import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticStruct286
import Proofs.MatrixLinear.PolynomialRingsNs86PolyCoeffSumMem
import Proofs.MatrixLinear.PolynomialRingsNs86SubmoduleProd2
import Proofs.PolynomialRings.PolynomialRingsNs86PolynomialRingsNs2098
import Proofs.MatrixLinear.PolynomialRingsNs86LinearLinIndepFinrank
import Proofs.PolynomialRings.PolynomialRingsNs86SuppCoeffLe
import Proofs.CoreArithmetic.PolynomialRingsNs86CoreArithmeticEq
import Proofs.MatrixLinear.WittSubspaceNs66AbsLe572
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEqPart2
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEq
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceEq
import Proofs.CoreArithmetic.PolynomialRingsNs74CoreArithmeticEq
import Proofs.AbelianHeights.AbelianHeightsNs502AbelianHeightsLe

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_prop_lem_2250 : DegStruct6 where
  linear := Arithmetic2.PolynomialRingsNs86.matrix_linear_eq_lem_1614
  relation := Arithmetic2.PolynomialRingsNs86.abelianHeightsDef_650
  zeros := Arithmetic2.PolynomialRingsNs86.polynomial_rings_eq_lem_7446
  rank := Arithmetic2.PolynomialRingsNs86.matrix_linear_eq_lem_12290
  small := PolynomialRingsNs86.core_arithmetic_eq_lem_16750
  transfer := Arithmetic2.PolynomialRingsNs86.polynomial_rings_eq_lem_4544
  degree := matrix_linear_eq_lem_2622
  witness := core_arithmetic_eq_lem_22202
  absDef_402 := core_arithmetic_eq_lem_9750
  traces := finrank_le_lem_178
  deriv_sum_eq_of_analytic_lem := core_arithmetic_eq_lem_9834
  fields := core_arithmetic_eq_lem_13950

theorem core_arithmetic_eq_lem_19446 (s : CoreArithmeticStruct286) (a : ℕ) (lift : MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolyExistsPred24)
    (minpoly : PolynomialRingsNs10.MvpolyPolyCoeffStruct20) (place : MatrixLinearNs2526.PolynomialRingsStruct376) (core_arithmetic_eq_lem_14346 : MatrixLinearNs2526.PolynomialRingsStruct130)
    (ext : MatrixLinearNs2526.PolynomialRingsStruct226) : AbelianHeightsNs502 a (artinGaloisDef_40 a 9) fun g => 2 ^ artinGaloisDef_40 a 9 g :=
  core_arithmetic_eq_lem_19940 s a core_arithmetic_prop_lem_2250 lift minpoly place core_arithmetic_eq_lem_14346 ext

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
