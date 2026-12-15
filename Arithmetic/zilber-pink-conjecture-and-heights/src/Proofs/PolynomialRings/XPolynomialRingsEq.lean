import Proofs.PolynomialRings.XArtinGaloisEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2820
import Proofs.CoreArithmetic.XCoreArithmeticNs1752
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 MvPolynomial
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' N d : ℕ} {a a' : ComplexAnalyticNs64 e.w 𝒞 e.s L}
  {b b' : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {κ κ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : CoreArithmeticNs1920 e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : CoreArithmeticNs1920 D.n ℚ}
variable (h3 : 3 < p) (m : κ ∈ matrix_linear_exists_lem_1216 D p 3) (m' : κ' ∈ matrix_linear_exists_lem_1216 D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (core_arithmetic_le_lem_1308 : 3 ∣ L') (h : ArtinGaloisNs3002 D D d α)
  (h' : ArtinGaloisNs3002 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * matrix_linear_prop_lem_860 p α = matrix_linear_prop_lem_860 p α' * κ)
include h3 m m' c l core_arithmetic_le_lem_1308 h h' o o' t
omit h3 m m' c l core_arithmetic_le_lem_1308 h h' o o' t
theorem polynomial_rings_eq_lem_2292 : IsInjMemPred := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( ideal_prime_lt_lem_2.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨mvpoly_poly_eq_lem_1232 β, polynomial_rings_prop_of_inj_lem_6 β, fun s r h i f t =>
  abs_dvd_lem s r i _ (artin_galois_eq_lem_8756 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => mvpoly_poly_eq_lem_1984 β h, fun P => ⟨polynomial_rings_eq_lem_5472 P h, polynomial_rings_eq_lem_2758 (polynomial_rings_eq_lem_5472 P h)⟩,
    fun _ c => polynomial_rings_exists_lem_506 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l core_arithmetic_le_lem_1308 m k k' o o' t => core_arithmetic_prop_of_abs_lem_38 h3 m m' c l core_arithmetic_le_lem_1308 k k' o o' t h⟩⟩)
end PureShimura.CoreArithmeticNs1734.X
