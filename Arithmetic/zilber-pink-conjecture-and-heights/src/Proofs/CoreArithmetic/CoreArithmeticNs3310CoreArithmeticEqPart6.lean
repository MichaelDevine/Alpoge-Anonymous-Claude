import Proofs.CoreArithmetic.CoreArithmeticNs3310CoreArithmeticEqPart2
import Proofs.PolynomialRings.XCoreArithmeticEq
import Proofs.CoreArithmetic.UCoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs1632MvpolyPolyCard
import Proofs.MatrixLinear.TensorLiouvilleNs96WittSubspace944
import Proofs.MatrixLinear.MatrixLinearNs1902ArtinGalois450
import Proofs.CoreArithmetic.PolynomialRingsNs1888SumProdEq
import Proofs.PolynomialRings.PolynomialRingsNs1500PolynomialRings1732
import Proofs.PolynomialRings.PolynomialRingsNs954TensorLiouville6
import Proofs.MatrixLinear.MatrixLinearNs1452NormExistsPred56
import Proofs.CoreArithmetic.CoreArithmeticNs3844CoreArithmeticSum
import Proofs.CoreArithmetic.PolynomialRingsNs642MatrixEq772Part3
import Proofs.MatrixLinear.MatrixLinearNs1244MatrixLinearEventually
import Proofs.MatrixLinear.MatrixLinearNs2428TensorLiouville6
import Proofs.ArtinGalois.ArtinGaloisNs3128TensorLiouville6
import Proofs.ArtinGalois.UArtinGalois2974

set_option autoImplicit false
namespace CoreArithmeticNs1418.CoreArithmeticNs3310
open MatrixLinearNs2372 CoreArithmeticNs2720

theorem core_arithmetic_eq_lem_19358 : X.IsCoreArithmeticLtPred12 := X.polynomial_rings_eq_lem_3840 abs_exists_lem core_arithmetic_eq_lem_2178 CoreArithmeticNs1418.core_arithmetic_eq_lem_226

theorem core_arithmetic_eq_lem_1910 : IsAbelianHeightsEqPred984 :=
  have c := P.matrix_linear_mem_lem_244 J.core_arithmetic_iff_lem_726
  IsCombinatoricsGraphLtPred14.core_arithmetic_eq_lem_1910 J.core_arithmetic_iff_lem_726 IsCombinatoricsGraphLtPred14.polynomial_rings_eq_lem_2514 (IsCombinatoricsGraphLtPred14.deriv_sum_eq_of_coeff_lem J.core_arithmetic_iff_lem_726 c IsCombinatoricsGraphLtPred14.polynomial_rings_eq_lem_2514 (P.sum_lt_lem_180 J.core_arithmetic_iff_lem_726 c P.core_arithmetic_ne_zero_lem_612 IsCombinatoricsGraphLtPred14.polynomial_rings_eq_lem_2514)) (IsCombinatoricsGraphLtPred14.deriv_eq_lem_502 J.core_arithmetic_iff_lem_726 c IsCombinatoricsGraphLtPred14.polynomial_rings_eq_lem_2514)

theorem core_arithmetic_eq_lem_9202 : EffectiveBound :=
  have b := U.MatrixLinearNs1632.core_arithmetic_eq_lem_17920 (core_arithmetic_eq_lem_3062 ⟨⟩)
  have g := U.PolynomialRingsNs1888.sum_prod_eq_lem_152 abs_exists_lem b
  have l := U.CoreArithmeticNs2850.convexMeasureDef_16 abs_exists_lem (core_arithmetic_eq_lem_13628 ⟨⟩) (core_arithmetic_eq_lem_22460 ⟨⟩) (core_arithmetic_eq_lem_1044 ⟨⟩) (core_arithmetic_eq_lem_24868 ⟨⟩) U.CoreArithmeticNs1416.conjecture_proved_entry
  U.top
    (U.PolynomialRingsNs954.polynomial_rings_exists_lem_382 abs_exists_lem (core_arithmetic_eq_lem_3366 ⟨⟩) b (U.TensorLiouvilleNs96.witt_subspace_prop_lem_944 (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_24438 ⟨⟩) (core_arithmetic_eq_lem_21636 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) b)
      (U.MatrixLinearNs1902.matrix_linear_eq_lem_5254 abs_exists_lem (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_3366 ⟨⟩) b) g
      (U.PolynomialRingsNs1500.polynomial_rings_eq_lem_3250 (core_arithmetic_eq_lem_18268 ⟨⟩) (core_arithmetic_eq_lem_23308 ⟨⟩) (core_arithmetic_eq_lem_23154 ⟨⟩) (core_arithmetic_eq_lem_16588 ⟨⟩)))
    l (U.MatrixLinearNs1244.matrix_linear_prop_lem_1048 abs_exists_lem b g U.MatrixLinearNs1452.matrixLinearDef_1292 U.CoreArithmeticNs1416.conjecture_proved_entry)
    (U.MatrixLinearNs2428.convexMeasureDef_16 abs_exists_lem (core_arithmetic_eq_lem_13628 ⟨⟩) (core_arithmetic_eq_lem_22460 ⟨⟩) (core_arithmetic_eq_lem_1044 ⟨⟩) (core_arithmetic_eq_lem_24868 ⟨⟩) U.MatrixLinearNs1452.matrixLinearDef_1292 U.CoreArithmeticNs1416.conjecture_proved_entry l) (U.ArtinGaloisNs3128.artin_galois_eq_lem_7748 J.core_arithmetic_iff_lem_596 abs_exists_lem)
    (U.artin_galois_prop_lem_3008 abs_exists_lem J.core_arithmetic_iff_lem_596 core_arithmetic_eq_lem_2178 core_arithmetic_eq_lem_24072 core_arithmetic_eq_lem_1910 core_arithmetic_eq_lem_6310 IsCombinatoricsGraphLtPred14.card_le_of_mvpoly_poly_lem_20 (MatrixLinearNs1854.matrix_linear_eq_lem_9222 J.core_arithmetic_eq_lem_22106 card_eq_lem_134)
      (IsCombinatoricsGraphLtPred14.eqn (core_arithmetic_eq_lem_21038 ⟨⟩) IsCombinatoricsGraphLtPred14.cut) J.core_arithmetic_eq_lem_4152 (MatrixLinearNs1854.matrix_linear_eq_lem_12960 J.core_arithmetic_eq_lem_22106))

end CoreArithmeticNs1418.CoreArithmeticNs3310
