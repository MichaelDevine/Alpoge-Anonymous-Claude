import Proofs.CoreArithmetic.DCoreArithmeticEqPart4
import Proofs.CoreArithmetic.DCoreArithmeticEqPart3
import Proofs.MatrixLinear.DMatrixLinearEq
import Proofs.ArtinGalois.DComputableAbsExists
import Proofs.ArtinGalois.DArtinGaloisEqPart2
import Proofs.ArtinGalois.DArtinGaloisEq
import Proofs.PolynomialRings.DPolynomialRingsEqPart4
import Proofs.MatrixLinear.DMatrixLinearEqPart2
import Proofs.CoreArithmetic.DCoreArithmeticEqPart9
import Proofs.CoreArithmetic.DCoreArithmeticEqPart2
import Proofs.PolynomialRings.DArtinGaloisStruct2
import Proofs.ArtinGalois.DSubmoduleIff
import Proofs.PolynomialRings.GPolynomialRingsEq
import Proofs.MatrixLinear.GNormIntegralEq
import Proofs.PolynomialRings.GMatrixLinearNe
import Proofs.ArtinGalois.GArtinGaloisAbs
import Proofs.CoreArithmetic.GCoreArithmeticEqPart6
import Proofs.CoreArithmetic.GCoreArithmeticEqPart5
import Proofs.CoreArithmetic.GCoreArithmeticEqPart3
import Proofs.ArtinGalois.GArtinGaloisEqPart2
import Proofs.PolynomialRings.GIdealExists40
import Proofs.MatrixLinear.GCoreArithmeticLt
import Proofs.CoreArithmetic.KCoreArithmetic3554
import Proofs.ArtinGalois.KFrames
import Proofs.CoreArithmetic.DCoreArithmetic3168

open Arithmetic2

namespace ProjectiveVarieties.K

theorem core_arithmetic_prop_lem_1044 : D.CoreArithmeticStruct486 where
  val_fld_4060 := D.core_arithmetic_eq_lem_5130
  polynomial_rings_eq_of_mvpoly_poly_lem_238 := D.core_arithmetic_eq_lem_6208
  val_fld_6164 := D.matrix_linear_eq_lem_3788
  val_fld_1190 := D.artin_galois_eq_lem_2604
  val_fld_5584 := D.artin_galois_eq_lem_9300
  components := D.artin_galois_eq_lem_5028
  val_fld_5264 := D.polynomial_rings_eq_lem_4620
  val_fld_5786 := D.matrix_linear_eq_lem_4566
  val_fld_2400 := D.core_arithmetic_eq_lem_10866
  val_fld_3314 := D.core_arithmetic_eq_lem_6610
  val_fld_1146 := D.polynomial_rings_eq_lem_3072
  core_arithmetic_eq_lem_6186 := D.polynomial_rings_prop_lem_54

theorem core_arithmetic_prop_lem_2882 : G.AbelianHeightsStruct66 where
  val_fld_304 := G.polynomial_rings_eq_lem_1628
  chartAt := G.matrix_linear_eq_lem_636
  val_fld_4218 := G.polynomial_rings_eq_lem_6912
  val_fld_2326 := G.artin_galois_eq_lem_3460
  val_fld_1488 := G.core_arithmetic_eq_lem_12010
  val_fld_2774 := G.core_arithmetic_eq_lem_15218
  val_fld_5298 := G.core_arithmetic_eq_lem_7174
  val_fld_2568 := G.artin_galois_eq_lem_4380
  pick := G.ideal_exists_lem_40
  inst := G.polynomial_rings_eq_lem_4348

theorem core_arithmetic_eq_lem_16656 : G.PolynomialRingsStruct178 :=
  ⟨core_arithmetic_eq_lem_12298, core_arithmetic_prop_lem_140.wittDef_14 core_arithmetic_eq_lem_15082, core_arithmetic_prop_lem_140.val_fld_4908 core_arithmetic_eq_lem_15082 core_arithmetic_eq_lem_4462 (core_arithmetic_prop_lem_140.wittDef_14 core_arithmetic_eq_lem_15082) B.core_arithmetic_eq_lem_4522.val_fld_5140⟩

theorem core_arithmetic_eq_lem_25214 : B.IsMvpolyPolyFinrankExistsPred22 := artin_galois_exists_lem_542 core_arithmetic_eq_lem_172 ProjectiveVarieties.core_arithmetic_eq_lem_20722.1.val_fld_328

theorem core_arithmetic_eq_lem_13838 : D.IsMvpolyPolyEqPred72 := artin_galois_eq_lem_698 core_arithmetic_eq_lem_172 (D.artin_galois_eq_lem_5500 core_arithmetic_eq_lem_15082 WittSubspaceNs904.core_arithmetic_eq_lem_22934 B.polynomial_rings_eq_lem_7430
  (D.artin_galois_mem_lem_934 core_arithmetic_eq_lem_15082 SmoothHypersurfaces.core_arithmetic_eq_lem_19960.compactness WittSubspaceNs904.core_arithmetic_eq_lem_200 (MatrixLinearNs858 core_arithmetic_eq_lem_15082)))

end ProjectiveVarieties.K

namespace ProjectiveVarieties.CoreArithmeticNs2538

theorem core_arithmetic_eq_lem_17060 : IsMvpolyPolyIdealLtPred16 := core_arithmetic_eq_lem_19356 core_arithmetic_eq_lem_15082 core_arithmetic_prop_lem_140 core_arithmetic_prop_lem_3072 core_arithmetic_eq_lem_306.1 (K.artin_galois_eq_lem_9520 K.core_arithmetic_eq_lem_25214)

theorem core_arithmetic_eq_lem_74 : BirationalCase.Szpiro ∧ BirationalCase.CoreArithmeticNs184 ∧ BirationalCase.ArtinGaloisNs1736 :=
  B.matrix_linear_prop_lem_2180 B.core_arithmetic_eq_lem_4522 B.core_arithmetic_prop_lem_2436 B.core_arithmetic_eq_lem_936 K.core_arithmetic_eq_lem_25214

theorem core_arithmetic_eq_lem_25090 : CoreArithmeticNs3902.IsMvpolyPolyIdealLtPred16 := fun a b ha hb =>
  D.polynomialRingsDef_18 a b ha (D.core_arithmetic_prop_lem_3168.prop_fld_2378 D.core_arithmetic_eq_lem_1208 core_arithmetic_eq_lem_306.1 K.core_arithmetic_eq_lem_13838 a b ha hb)

theorem core_arithmetic_eq_lem_1052 : CoreArithmeticNs3902.General :=
  D.core_arithmetic_prop_lem_1172 D.core_arithmetic_eq_lem_1208 K.core_arithmetic_eq_lem_12298 D.core_arithmetic_prop_lem_3168 K.core_arithmetic_prop_lem_1044 D.core_arithmetic_eq_lem_13868 D.abs_exists_lem_226 B.core_arithmetic_eq_lem_936 K.core_arithmetic_eq_lem_13838

theorem core_arithmetic_eq_lem_962 : GeneralTypeCase.ArtinGaloisNs2364 := (G.matrix_linear_prop_lem_2180 K.core_arithmetic_eq_lem_16656 K.core_arithmetic_prop_lem_2882).2 core_arithmetic_eq_lem_1052

theorem core_arithmetic_eq_lem_7958 : GeneralTypeCase.IsMvpolyPolyIdealLtPred :=
  K.core_arithmetic_prop_lem_2882.inst K.core_arithmetic_eq_lem_16656 (K.core_arithmetic_prop_lem_2882.val_fld_304 K.core_arithmetic_eq_lem_16656) (K.core_arithmetic_prop_lem_2882.chartAt K.core_arithmetic_eq_lem_16656 (K.core_arithmetic_prop_lem_2882.val_fld_304 K.core_arithmetic_eq_lem_16656))

end ProjectiveVarieties.CoreArithmeticNs2538
