import Proofs.PolynomialRings.CoreArithmeticNs3740PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3740IdealEq218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PureShimura.SchemesCurvesNs588 (CoreArithmeticNs2678 matrix_linear_eq_lem_3778 core_arithmetic_prop_of_ideal_lem_10 combinatorics_graph_eq_lem_798 ideal_le_lem_62 matrix_linear_le_lem core_arithmetic_eq_of_prime_lem_26 core_arithmetic_eq_lem_6920 SchemesCurvesNs856 ideal_exists_lem_74)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : CoreArithmeticNs1920 n A}
  {Z Z' : IsPolynomialRingsEqPred490 n A}
variable {U V : SchemesCurvesNs794 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
namespace WittSubspaceNs754
variable (K : WittSubspaceNs754 p H μ) (ok : a.ConvexMeasureSitesNs2 p H μ ⊤)
include K ok
variable (el : IsIdealExistsPred70) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (w : SchemesCurvesNs410 p W) (mvpoly_poly_le_of_submodule_lem : Lift p σ)
include el sum_eq_lem_1098 w mvpoly_poly_le_of_submodule_lem
end WittSubspaceNs754
theorem core_arithmetic_eq_lem_6316 (el : IsIdealExistsPred70) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) : IsCoreArithmeticIffPred54 := PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3866.up ( core_arithmetic_prop_lem_1232 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w mvpoly_poly_le_of_submodule_lem => by
  subst e
  exact ⟨K.polynomial_rings_eq_lem_2676 ok el sum_eq_lem_1098 w mvpoly_poly_le_of_submodule_lem, fun _ I => ⟨K.polynomial_rings_exists_lem_476 el sum_eq_lem_1098 w mvpoly_poly_le_of_submodule_lem I, fun _ _ _ z _ => K.polynomial_rings_iff_lem_202 ok I z⟩⟩)
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
