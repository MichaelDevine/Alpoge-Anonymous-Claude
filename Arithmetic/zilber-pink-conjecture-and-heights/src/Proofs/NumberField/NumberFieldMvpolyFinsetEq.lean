import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField IsDedekindDomain

namespace AuxNs4851

theorem eq_of_mvpoly_lem_189 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (c x y : R) : auxDef_426 G (c * x) (c * y) = c ^ q * auxDef_426 G x y := by
  have aux_sym_2202 : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold auxDef_426
  rw [aux_sym_2202, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aux_iff_lem_1050 {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (auxDef_426 G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (auxDef_426 G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have aux_sym_1515 : b ^ q * auxDef_426 G a₁ μ = μ ^ q * auxDef_426 G a b := by
    rw [← eq_of_mvpoly_lem_189 hG, ← eq_of_mvpoly_lem_189 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (auxDef_426 G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (auxDef_426 G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation aux_sym_1515
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have h_step_34493 : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ h_step_34493]

end AuxNs4851

theorem aux_lem_17072 : AuxNs4851 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold mvpolyFinrankIdealDef_2
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (AuxNs4851.aux_iff_lem_1050 hG hb hμ h v)]

end aux_sym_5167.AuxNs477
