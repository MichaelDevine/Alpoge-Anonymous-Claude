import Proofs.CoreArithmetic.WittSubspaceNs904CoreArithmetic2590
import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart2
import Proofs.ArtinGalois.HyperbolicMvpolyPolyIdeal
import Proofs.PolynomialRings.PolynomialRingsNs2182PolynomialRingsEq
import Proofs.ArtinGalois.HyperbolicArtinGalois982

namespace Arithmetic2.Hyperbolic

theorem artin_galois_eq_lem_3158 : MvpolyPolyAbsStruct42 :=
  abs_eq_lem_80 WittSubspaceNs904.core_arithmetic_eq_lem_9454 polynomial_rings_eq_lem_932 core_arithmetic_eq_lem_1232

theorem artin_galois_eq_lem_3464 : HyperbolicFinite := by
  intro k _ _ _ N G hG h F _ _ _
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  exact artin_galois_eq_lem_3158 k N G (IntermediateField.fg_of_noetherian _) hG h F

theorem artin_galois_eq_lem_6462 : MvpolyPolyAbsStruct24 :=
  abs_eq_lem_590 WittSubspaceNs904.core_arithmetic_eq_lem_9454 polynomial_rings_eq_lem_932 core_arithmetic_eq_lem_15680

theorem artin_galois_eq_lem_9168 : MvpolyPolyIdealStruct180 := artin_galois_eq_lem_8360 WittSubspaceNs904.core_arithmetic_eq_lem_10680 polynomial_rings_eq_lem_932

end Arithmetic2.Hyperbolic
