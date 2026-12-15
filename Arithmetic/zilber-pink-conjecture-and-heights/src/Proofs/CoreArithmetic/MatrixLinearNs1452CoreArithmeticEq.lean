import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixEq306
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452ExplicitInequalities
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticNs2060
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
variable {g g' s s' : CoreArithmeticNs1920 n R} {w w' : coreArithmeticDef_664 l}
theorem core_arithmetic_eq_lem_3226 : IsCoreArithmeticIffPred38 :=
  PureShimuraBounds.CoreArithmeticNs3352.core_arithmetic_eq_lem_8278 core_arithmetic_mem_lem_478 (PureShimuraBounds.MatrixLinearNs1452.schemes_curves_prop_lem_20 PureShimuraBounds.CoreArithmeticNs3352.artin_galois_eq_lem_7656).aut
end PureShimura.MatrixLinearNs1452
