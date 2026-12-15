import Proofs.ArtinGalois.DClear
import Proofs.CoreArithmetic.DCoreArithmeticEq
import Proofs.PolynomialRings.DPolynomialRingsEq
import Proofs.PolynomialRings.DPolynomialRingsEqPart5
import Proofs.PolynomialRings.MvpolyPolySupp
import Proofs.PolynomialRings.DPolynomialRingsEqPart7
import Proofs.CoreArithmetic.CoreArithmeticEqPart32
import Proofs.MatrixLinear.DMatrixLinearEqPart5
import Proofs.CoreArithmetic.DDerivEq530
import Proofs.MatrixLinear.DMatrixLinearEqPart4
import Proofs.PolynomialRings.PolynomialRingsEqPart2
import Proofs.MatrixLinear.DMatrixLinearEqPart3
import Proofs.CoreArithmetic.DCoreArithmeticEqPart6
import Proofs.ArtinGalois.DLow
import Proofs.ArtinGalois.DArtinGaloisIff
import Proofs.PolynomialRings.DPolynomialRingsLt
import Proofs.ArtinGalois.MatrixLinearNs992SuppCoeffEq
import Proofs.CoreArithmetic.CoreArithmeticEqPart29
import Proofs.CoreArithmetic.CoreArithmeticEqPart10
import Proofs.PolynomialRings.DPolynomialRingsEqPart2
import Proofs.PolynomialRings.DPolynomialRingsEqPart6
import Proofs.PolynomialRings.DPolynomialRingsLtPart2
import Proofs.ArtinGalois.DArtinGaloisMemPart2
import Proofs.ArtinGalois.DArtinGaloisEqPart3
import Proofs.ArtinGalois.DArtinGaloisMem
import Proofs.PolynomialRings.DPolynomialRingsEqPart3
import Proofs.PolynomialRings.WCoreArithmeticNs410
import Proofs.CoreArithmetic.WComputableCardEq
import Proofs.CoreArithmetic.WCoreArithmeticEq
import Proofs.PolynomialRings.WPolynomialRingsEq
import Proofs.PolynomialRings.WPolynomialRingsEqPart2
import Proofs.MatrixLinear.WHom
import Proofs.CoreArithmetic.ECoreArithmetic1740
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsEqPart23
import Proofs.CoreArithmetic.ProjectiveVarietiesMatrixLinearNs858
import Proofs.PolynomialRings.BPolynomialRingsEqPart9
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticEqPart19
import Proofs.CoreArithmetic.SmoothHypersurfacesCoreArithmetic890

open Arithmetic2

namespace ProjectiveVarieties.D

theorem core_arithmetic_prop_lem_3168 : CoreArithmeticStruct484 where
  val_fld_200 := artin_galois_eq_lem_5488
  val_fld_4096 := core_arithmetic_eq_lem_3702
  val_fld_3146 := polynomial_rings_eq_lem_6850
  val_fld_5380 := polynomial_rings_eq_lem_6246
  summand := mvpoly_poly_supp_eq_lem_4
  content := polynomial_rings_eq_lem_3268
  proper := core_arithmetic_eq_lem_20976
  val_fld_4168 := matrix_linear_eq_lem_12800
  val_fld_5824 := deriv_eq_lem_530
  val_fld_4916 := matrix_linear_eq_lem_12236
  val_fld_2768 := polynomial_rings_eq_lem_4834
  val_fld_5698 := matrix_linear_eq_lem_7156
  IsAbsEqPred26 := core_arithmetic_eq_lem_7028
  val_fld_3170 := artin_galois_eq_lem_3850
  prop_fld_1506 := artin_galois_lt_lem_136
  prop_fld_2378 := polynomial_rings_lt_lem_242
  val_fld_620 := artin_galois_eq_lem_10252
  val_fld_1274 := core_arithmetic_eq_lem_22414
  val_fld_2812 := core_arithmetic_eq_lem_6074
  val_fld_1362 := polynomial_rings_eq_lem_6756
  val_fld_538 := polynomial_rings_eq_lem_4116
  linear := polynomial_rings_lt_lem_56

theorem core_arithmetic_eq_lem_1208 : CoreArithmeticStruct316 :=
  have o := core_arithmetic_eq_lem_15082
  have e := E.core_arithmetic_eq_lem_20606.val_fld_2690
  ⟨o, polynomial_rings_eq_lem_5328 o, SmoothHypersurfaces.core_arithmetic_eq_lem_7966, W.CoreArithmeticNs410 o e, W.computable_eq_lem_292 o e (W.CoreArithmeticNs410 o e)
    (W.computable_card_eq_lem o e) (W.core_arithmetic_eq_lem_11232 o e) (W.polynomial_rings_eq_lem_2308 o e (E.core_arithmetic_prop_lem_1740.val_fld_3912 o E.core_arithmetic_eq_lem_20606))
    (W.polynomial_rings_eq_lem_4584 o e)⟩

theorem core_arithmetic_eq_lem_13868 : LogHeightFinrankSumStruct4 := artin_galois_mem_lem_748 WittSubspaceNs904.mvpoly_poly_eq_lem_2628

theorem abs_exists_lem_226 : LogHeightDiscrFinrankStruct2 := polynomial_rings_eq_lem_6184 core_arithmetic_eq_lem_15082 WittSubspaceNs904.polynomial_rings_eq_lem_6122 WittSubspaceNs904.abelian_heights_eq_lem_624

theorem polynomialRingsDef_18 : ∀ a b, 0 < a → IsMvpolyPolyCoeffExistsPred2 a b → CoreArithmeticNs3902.PolynomialRingsNs100 a b := abelian_heights_eq_lem_2838 core_arithmetic_eq_lem_1208 core_arithmetic_prop_lem_3168 core_arithmetic_eq_lem_13868 abs_exists_lem_226

end ProjectiveVarieties.D

namespace ProjectiveVarieties.CoreArithmeticNs3902

theorem core_arithmetic_eq_lem_118 : Torsion2 := fun a ha =>
  have z := SmoothHypersurfaces.core_arithmetic_eq_lem_19960
  D.polynomialRingsDef_18 a 0 ha (D.core_arithmetic_prop_lem_3168.prop_fld_1506 D.core_arithmetic_eq_lem_1208 core_arithmetic_eq_lem_9254 (core_arithmetic_eq_lem_24664 SmoothHypersurfaces.core_arithmetic_prop_lem_2436 (core_arithmetic_prop_lem_590.val_fld_6032 z.val_fld_6496
    (Hyperbolic.core_arithmetic_prop_lem_2590.val_fld_2710 z.val_fld_860 z.IsMvpolyPolyAbsEventuallyPred)) core_arithmetic_prop_lem_764 core_arithmetic_prop_lem_2436)
    (core_arithmetic_prop_lem_2122 SmoothHypersurfaces.core_arithmetic_prop_lem_2436 ProjectiveVarieties.core_arithmetic_eq_lem_20722.1 (SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_18732 SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_22030) ProjectiveVarieties.core_arithmetic_eq_lem_20722.2 core_arithmetic_prop_lem_764 core_arithmetic_prop_lem_2436)
    (D.artin_galois_eq_lem_5500 core_arithmetic_eq_lem_15082 WittSubspaceNs904.core_arithmetic_eq_lem_22934 B.polynomial_rings_eq_lem_7430
      (D.artin_galois_mem_lem_934 core_arithmetic_eq_lem_15082 z.compactness WittSubspaceNs904.core_arithmetic_eq_lem_200 (MatrixLinearNs858 core_arithmetic_eq_lem_15082))) a ha)

end ProjectiveVarieties.CoreArithmeticNs3902
