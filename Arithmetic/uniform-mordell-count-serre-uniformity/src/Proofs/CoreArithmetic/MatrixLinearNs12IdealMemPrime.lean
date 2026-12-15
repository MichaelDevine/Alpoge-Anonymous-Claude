module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68

public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Polynomial NumberField IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra

namespace CoreArithmeticNs2370

theorem ideal_mem_of_prime_lem_12 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) (hp : 0 < p) (ζ : 𝓞 L) (deriv_coeff_nat_deg_le_lem_6 : ζ ^ p = 1)
    (hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤) :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hint : IsIntegral (𝓞 F) ζ := Algebra.IsIntegral.isIntegral ζ
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval ζ (X ^ p - 1 : (𝓞 F)[X]) = 0 := by simp [deriv_coeff_nat_deg_le_lem_6]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint witt_subspace_prop_of_mvpoly_poly_lem_138
  have diff_deriv_eq_lem_12 := congrArg (fun q => aeval ζ (derivative q)) hg
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at diff_deriv_eq_lem_12
  have hmem : aeval ζ (derivative (minpoly (𝓞 F) ζ)) * aeval ζ g ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 F) F L ζ hadj)
  rw [← diff_deriv_eq_lem_12] at hmem
  have hp1 : ζ ^ (p - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hp, deriv_coeff_nat_deg_le_lem_6]
  have := Ideal.mul_mem_right ζ _ hmem
  simpa [mul_assoc, hp1] using this

end CoreArithmeticNs2370

theorem core_arithmetic_lt_lem_284 : CoreArithmeticNs2370 := by
  intro F L _ _ _ _ _ p hp hcyc v w hwv core_arithmetic_eq_lem_15176
  have hpos : 0 < p := hp.out.pos
  have : NeZero p := ⟨hpos.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  let ζ : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hpos⟩
  have deriv_coeff_nat_deg_le_lem_6 : ζ ^ p = 1 := by
    ext
    simp only [map_pow, map_one]
    exact hζ.pow_eq_one
  have hadj : Algebra.adjoin F {algebraMap (𝓞 L) L ζ} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hmem := CoreArithmeticNs2370.ideal_mem_of_prime_lem_12 p hpos ζ deriv_coeff_nat_deg_le_lem_6 hadj
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
    by_contra h_sum_eq_zero_hyp
    have hdvd := (dvd_differentIdeal_iff (P := w.asIdeal)).mpr h_sum_eq_zero_hyp
    have hw : algebraMap (𝓞 F) (𝓞 L) (p : 𝓞 F) ∈ w.asIdeal := by
      rw [map_natCast]
      exact Ideal.dvd_iff_le.mp hdvd hmem
    have hv' : (p : 𝓞 F) ∈ v.asIdeal := by
      rw [← hwv]
      exact hw
    have hlt := (v.valuation_lt_one_iff_mem (K := F) (p : 𝓞 F)).mpr hv'
    simp [core_arithmetic_eq_lem_15176] at hlt
  exact Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 F)

end Arithmetic2.Variants.MatrixLinearNs12
