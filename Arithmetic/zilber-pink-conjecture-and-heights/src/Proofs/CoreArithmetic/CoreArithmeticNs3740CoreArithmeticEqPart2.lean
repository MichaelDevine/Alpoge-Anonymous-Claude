import Proofs.CoreArithmetic.CoreArithmeticNs3740CoreArithmeticNs1746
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
variable {s : ℤ} {c : A} {u : CoreArithmeticNs1920 n A} {ν : Fin l → ℤ}
theorem core_arithmetic_eq_lem_752 : IsCoreArithmeticExistsPred396 := PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3866.up ( core_arithmetic_prop_lem_1232 fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w mvpoly_poly_le_of_submodule_lem _ I _ _ _ _ _ P h_step_hyp_60564 f =>
  ⟨K.core_arithmetic_exists_lem_116 I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.core_arithmetic_exists_lem_528 I.ok.1 P I.ok.2.2 f q w.2.1 (core_arithmetic_mem_of_ideal_lem_12 (mem_span_singleton_self _) (core_arithmetic_exists_lem_1356 w) (ideal_le_lem_62 h_step_hyp_60564 mvpoly_poly_le_of_submodule_lem)) h).2⟩)
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
