import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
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
variable {i j : Fin n} {m : ℤ} {ν μ ρ : Fin l → ℤ} {Λ Λ' : ArtinGaloisFramesNs l} {Ψ : Set (Fin l → ℤ)} {g g' u : CoreArithmeticNs1920 n R}
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R))
include h2
variable (s : Function.Surjective φ)
include s
end
section
variable (γ : ArtinGaloisNs636 H R) (z : ∀ v ∈ Λ', v ∈ Λ ∧ v ⬝ᵥ μ = 0)
include γ z
end
variable (γ : MatrixLinearNs2206 H R) (δ : CoreArithmeticNs654 H R)
include γ δ
omit γ δ
theorem Std.core_arithmetic_le_lem_1712 (σ : Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → MatrixLinearNs2206 H R ∧ CoreArithmeticNs654 H R :=
  PureShimuraBounds.CoreArithmeticNs3352.mvpoly_poly_coeff_ne_zero_lem 1 σ.submoduleZmodDef_2 fun _ => PureShimuraBounds.CoreArithmeticNs3352.artin_galois_prop_lem_2462 σ.submoduleZmodDef_2 (PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_exists_lem_1098 σ)
end PureShimura.MatrixLinearNs1452
