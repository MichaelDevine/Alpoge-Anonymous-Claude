import Proofs.MatrixLinear.SchemesCurvesNs592GaloisMem4
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticPrime
import Proofs.CoreArithmetic.MatrixLinearNs2294CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 MatrixLinearNs2294
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs1452.MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
open LT.A (LinearRecurrenceNs94)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {H : ArtinGaloisNs1828 D.n l} {P : CoreArithmeticNs1920 D.n ℂ}
theorem core_arithmetic_eq_lem_6678 : IsCoreArithmeticEqPred946 :=
  fun w finrankDef_12 norm_sum_eq_lem_28 => PureShimuraBounds.CoreArithmeticNs3352.core_arithmetic_prop_of_prime_lem_42 (matrix_linear_eq_lem_12920 w finrankDef_12 norm_sum_eq_lem_28) (PureShimuraBounds.MatrixLinearNs1452.matrix_linear_eq_lem_2494 w)
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
