import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField IsDedekindDomain

namespace AbelianHeightsNs418

theorem abelian_heights_eq_of_mvpoly_poly_lem_50 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (c x y : R) : coeffSumDef_4 G (c * x) (c * y) = c ^ q * coeffSumDef_4 G x y := by
  have matrix_linear_exists_lem_288 : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold coeffSumDef_4
  rw [matrix_linear_exists_lem_288, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem abelian_heights_iff_of_mvpoly_poly_lem_2 {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (coeffSumDef_4 G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (coeffSumDef_4 G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have zmodDef_48 : b ^ q * coeffSumDef_4 G a₁ μ = μ ^ q * coeffSumDef_4 G a b := by
    rw [← abelian_heights_eq_of_mvpoly_poly_lem_50 hG, ← abelian_heights_eq_of_mvpoly_poly_lem_50 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (coeffSumDef_4 G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (coeffSumDef_4 G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation zmodDef_48
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have h_lt_hyp_1418 : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ h_lt_hyp_1418]

end AbelianHeightsNs418

theorem abelian_heights_eq_lem_1672 : AbelianHeightsNs418 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold IsPrimeSpectrumIdealNormIdealLtPred10
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (AbelianHeightsNs418.abelian_heights_iff_of_mvpoly_poly_lem_2 hG hb hμ h v)]

end Arithmetic2.WittSubspaceNs82
