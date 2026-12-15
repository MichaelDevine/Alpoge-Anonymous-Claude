import Proofs.WittSubspace.FPolynomialRingsNs1980

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace PolynomialRingsNs1980
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1980 F r)

theorem polynomial_rings_eq_lem_5416 : (R.M₁ : 𝓞 F) = (R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.nb * R.core_arithmetic_le_lem_4224 := by
  simp only [M₁]; push_cast; ring

theorem polynomial_rings_eq_lem_1580 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem polynomial_rings_eq_lem_3802 : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have matrix_linear_eq_lem_13958 : (R.sum_le_lem_288 : 𝓞 F) * R.a = R.U * R.a₂ := R.matrix_linear_eq_lem_13958
  have hz : R.ζ ^ r * R.α ^ r = (R.polynomialRingsDef_692 : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [polynomial_rings_eq_lem_5416]; simp only [a₁]
  linear_combination (R.U * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224 * R.a₂) * hz -
    ((R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.nb * R.core_arithmetic_le_lem_4224) * matrix_linear_eq_lem_13958

theorem polynomial_rings_eq_lem_418 : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have artin_galois_le_lem_2990 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.artin_galois_le_lem_2990
  have hx : R.ξ ^ r * R.β ^ r = (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [polynomial_rings_eq_lem_5416]; simp only [b₁]
  linear_combination (R.V * (R.polynomialRingsDef_692 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224 * R.b₂) * hx -
    ((R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.core_arithmetic_le_lem_4224) * artin_galois_le_lem_2990

theorem polynomial_rings_eq_lem_5520 : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have mvpoly_poly_eq_lem_1066 : (R.core_arithmetic_le_lem_4224 : 𝓞 F) * R.c = R.W * R.c₂ := R.mvpoly_poly_eq_lem_1066
  rw [polynomial_rings_eq_lem_5416]; simp only [c₁]
  linear_combination -((R.polynomialRingsDef_692 : 𝓞 F) ^ r * (R.artin_galois_le_lem_2234 : 𝓞 F) ^ r * R.sum_le_lem_288 * R.nb) * mvpoly_poly_eq_lem_1066

end PolynomialRingsNs1980

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : PolynomialRingsNs1980 F r)

theorem polynomial_rings_eq_lem_3340 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = R.α := rfl
theorem polynomial_rings_eq_lem_3590 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.artinGaloisDef_44 = R.β := rfl
theorem polynomial_rings_eq_lem_3216 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.absDef_20 = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem polynomial_rings_eq_lem_788 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem polynomial_rings_eq_lem_3464 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem polynomial_rings_eq_lem_1962 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem polynomial_rings_eq_lem_4490 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem polynomial_rings_eq_lem_7452 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem polynomial_rings_eq_lem_6284 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.s = R.t₀ := rfl
theorem polynomial_rings_eq_lem_746 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.t = R.s₀ + R.t₀ := rfl
theorem polynomial_rings_eq_lem_4480 : mvpolyPolyDef_268 R ArtinGaloisFramesNs.IsSuppAbsLePred = R.φ := rfl
theorem polynomial_rings_eq_lem_6332 : mvpolyPolyDef_268 R (ArtinGaloisFramesNs.q 0) = R.t' * R.c₁ := rfl
theorem polynomial_rings_eq_lem_7106 : mvpolyPolyDef_268 R (ArtinGaloisFramesNs.q 1) = R.s' * R.c₁ := rfl
theorem polynomial_rings_eq_lem_5516 : mvpolyPolyDef_268 R (ArtinGaloisFramesNs.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem polynomial_rings_eq_lem_2914 : aeval (mvpolyPolyDef_268 R) (tensorPower r 0) = R.U := by
  simp only [tensorPower, map_prod, map_pow, aeval_X]; rfl
theorem polynomial_rings_eq_lem_4208 : aeval (mvpolyPolyDef_268 R) (tensorPower r 1) = R.V := by
  simp only [tensorPower, map_prod, map_pow, aeval_X]; rfl
theorem polynomial_rings_eq_lem_2156 : aeval (mvpolyPolyDef_268 R) (tensorPower r 2) = R.W := by
  simp only [tensorPower, map_prod, map_pow, aeval_X]; rfl
theorem polynomial_rings_eq_zero_lem_132 : aeval (mvpolyPolyDef_268 R) (wittSubspaceDef_534 r) = R.φ := by
  simp only [wittSubspaceDef_534, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem polynomial_rings_eq_zero_lem_190 : aeval (mvpolyPolyDef_268 R) (rel r 0) = 0 := by
  have e : rel r 0 = X ArtinGaloisFramesNs.absDef_20 - tensorPower r 0 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 1) + X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * tensorPower r 1 * X (ArtinGaloisFramesNs.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, polynomial_rings_eq_lem_2914, polynomial_rings_eq_lem_4208, polynomial_rings_eq_lem_2156, polynomial_rings_eq_lem_3216, polynomial_rings_eq_lem_7106,
    polynomial_rings_eq_lem_5516, polynomial_rings_eq_lem_3590, PolynomialRingsNs1980.s', PolynomialRingsNs1980.t']
  linear_combination (R.U * R.a₁) * R.polynomial_rings_eq_lem_1580 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.core_arithmetic_le_lem_5014 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.polynomial_rings_eq_lem_5520 + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.polynomial_rings_eq_lem_418

theorem polynomial_rings_eq_zero_lem_464 : aeval (mvpolyPolyDef_268 R) (rel r 1) = 0 := by
  have e : rel r 1 = X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - tensorPower r 1 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 0) - X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * tensorPower r 0 * X (ArtinGaloisFramesNs.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, polynomial_rings_eq_lem_2914, polynomial_rings_eq_lem_4208, polynomial_rings_eq_lem_2156, polynomial_rings_eq_lem_788, polynomial_rings_eq_lem_6332,
    polynomial_rings_eq_lem_5516, polynomial_rings_eq_lem_3340, PolynomialRingsNs1980.s', PolynomialRingsNs1980.t']
  linear_combination (R.V * R.b₁) * R.polynomial_rings_eq_lem_1580 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.core_arithmetic_le_lem_5014 -
    (R.V * R.t₀ * R.b₁) * R.polynomial_rings_eq_lem_5520 + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.polynomial_rings_eq_lem_3802

theorem polynomial_rings_eq_zero_lem_482 : aeval (mvpolyPolyDef_268 R) (rel r 2) = 0 := by
  have e : rel r 2 = X ArtinGaloisFramesNs.a - X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * X ArtinGaloisFramesNs.absDef_20 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, polynomial_rings_eq_lem_3464, polynomial_rings_eq_lem_3340, polynomial_rings_eq_lem_3216]
  linear_combination (-(R.μ : 𝓞 F)) * R.polynomial_rings_eq_lem_3802

theorem polynomial_rings_eq_zero_lem_404 : aeval (mvpolyPolyDef_268 R) (rel r 3) = 0 := by
  have e : rel r 3 = X ArtinGaloisFramesNs.b - X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, polynomial_rings_eq_lem_1962, polynomial_rings_eq_lem_3590, polynomial_rings_eq_lem_788]
  linear_combination (-(R.μ : 𝓞 F)) * R.polynomial_rings_eq_lem_418

theorem polynomial_rings_eq_zero_lem_470 : aeval (mvpolyPolyDef_268 R) (rel r 4) = 0 := by
  have e : rel r 4 = X ArtinGaloisFramesNs.c - (X ArtinGaloisFramesNs.a + X ArtinGaloisFramesNs.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, polynomial_rings_eq_lem_3464, polynomial_rings_eq_lem_1962, polynomial_rings_eq_lem_4490]
  ring

theorem polynomial_rings_eq_zero_lem_220 : aeval (mvpolyPolyDef_268 R) (rel r 5) = 0 := by
  have e : rel r 5 = X ArtinGaloisFramesNs.m - (X ArtinGaloisFramesNs.s * X ArtinGaloisFramesNs.b + X ArtinGaloisFramesNs.t * X ArtinGaloisFramesNs.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, polynomial_rings_eq_lem_7452, polynomial_rings_eq_lem_6284, polynomial_rings_eq_lem_746, polynomial_rings_eq_lem_3464, polynomial_rings_eq_lem_1962]
  linear_combination (R.μ : 𝓞 F) * R.polynomial_rings_eq_lem_1580 - ((R.μ : 𝓞 F) * R.M₁) * R.core_arithmetic_le_lem_5014

theorem polynomial_rings_eq_zero_lem_350 : aeval (mvpolyPolyDef_268 R) (rel r 6) = 0 := by
  have e : rel r 6 = X ArtinGaloisFramesNs.IsSuppAbsLePred - wittSubspaceDef_534 r := rfl
  rw [e]
  simp only [map_sub, aeval_X, polynomial_rings_eq_lem_4480, polynomial_rings_eq_zero_lem_132, sub_self]

end

theorem polynomial_rings_eq_lem_1304 : PolynomialRingsNs1880 := by
  intro F _ _ r R i
  fin_cases i
  exacts [polynomial_rings_eq_zero_lem_190 R, polynomial_rings_eq_zero_lem_464 R, polynomial_rings_eq_zero_lem_482 R, polynomial_rings_eq_zero_lem_404 R, polynomial_rings_eq_zero_lem_470 R, polynomial_rings_eq_zero_lem_220 R, polynomial_rings_eq_zero_lem_350 R]

end Arithmetic2.F
