import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206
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
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 S : Set (Fin l → ℤ)} {g t : CoreArithmeticNs1920 n R}
theorem Std.core_arithmetic_le_lem_5920 (σ : Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ (∀ {i j m ν}, MatrixLinearNs510 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → MatrixLinearNs2206 H R :=
  PureShimuraBounds.CoreArithmeticNs3352.mvpoly_poly_coeff_ne_zero_lem 1 σ.convexMeasureDef_464 fun _ => PureShimuraBounds.CoreArithmeticNs3352.artin_galois_prop_lem_2462 σ.convexMeasureDef_464 (PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_exists_lem_1140 σ)
theorem core_arithmetic_eq_lem_24160 : IsAbsExistsPred212 :=
  PureShimuraBounds.CoreArithmeticNs3352.core_arithmetic_eq_lem_8278 ArtinGaloisNs688 (PureShimuraBounds.MatrixLinearNs1452.schemes_curves_prop_lem_20 PureShimuraBounds.CoreArithmeticNs3352.artin_galois_eq_lem_7656).rel
end PureShimura.MatrixLinearNs1452
