import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1726
open Genus

theorem polynomial_rings_eq_of_mvpoly_poly_lem_820 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : IsSuppCoeffSumIffPred δ Δ) {K : Type} [Field K]
    (a : K) (G : PolynomialRingsNs232 K) : value_2 Δ (C a * G) = a ^ (3 * (δ - 1) ^ 2) * value_2 Δ G := by
  unfold value_2
  have hc : (fun m => (C a * G).coeff m) = fun m => a * G.coeff m := by
    funext m; simp [coeff_C_mul]
  rw [hc]
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 := hΔ.1 (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← IsPolyCoeffNatDegLePred6]
  simp [Finsupp.weight_apply, Finsupp.sum]
  ring

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_66 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ) (hΔ : IsSuppCoeffSumIffPred δ Δ)
    {K : Type} [Field K] [CharZero K] (G : PolynomialRingsNs232 K) (hG : G.IsHomogeneous δ) (hs : IsSmoothForm G) :
    value_2 Δ G ≠ 0 := by
  intro h0
  set L := AlgebraicClosure K
  have mvpoly_poly_coeff_eq_lem_106 : value_2 Δ (map (algebraMap K L) G) = algebraMap K L (value_2 Δ G) := by
    unfold value_2
    rw [← MvPolynomial.aeval_algebraMap_apply]
    congr 1
  obtain ⟨x, hx, h_log_height_hyp_54⟩ := ((hΔ.2.2 L (map (algebraMap K L) G) (hG.map _)).1 (by rw [mvpoly_poly_coeff_eq_lem_106, h0, map_zero]))
  have hpd : ∀ i, (pderiv i G).eval₂ (algebraMap K L) x = 0 := by
    intro i
    have := congrFun h_log_height_hyp_54 i
    simp only [deriv_sum_eq_lem_42, Pi.zero_apply] at this
    rw [pderiv_map, aeval_map_algebraMap] at this
    simpa [aeval_def] using this
  apply hx
  refine hs L (algebraMap K L) x ?_ hpd
  have he := congrArg (eval₂ (algebraMap K L) x) hG.sum_X_mul_pderiv
  simp only [eval₂_sum, eval₂_mul, eval₂_X, hpd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul, eval₂_natCast] at he
  have prop_fld_1244 : (δ : L) ≠ 0 := by exact_mod_cast (show δ ≠ 0 by omega)
  exact (mul_eq_zero.mp he.symm).resolve_left prop_fld_1244

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs1726
