module

public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial

namespace CombinatoricsGraphNs30

theorem poly_deriv_supp_eq_lem_6 (G : BinaryPolynomial) (n : ℕ) : (mvpoly_poly_tot_deg_le_lem G).coeff n = derivative (G.coeff n) := by
  simp only [mvpoly_poly_tot_deg_le_lem, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem deriv_coeff_eq_lem_68 (p q : BinaryPolynomial) : mvpoly_poly_tot_deg_le_lem (p * q) = mvpoly_poly_tot_deg_le_lem p * q + p * mvpoly_poly_tot_deg_le_lem q := by
  ext1 n
  simp only [poly_deriv_supp_eq_lem_6, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem core_arithmetic_eq_lem_13820 {G h : BinaryPolynomial} (hs : Smooth2 G) (hd : h * h ∣ G) : IsUnit h := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨p, q, r, e⟩ := hs
  refine isUnit_of_dvd_one ?_
  rw [← e]
  have h₁ : h ∣ mvpoly_poly_tot_deg_le_lem (h * h * k) := by
    rw [mul_assoc, deriv_coeff_eq_lem_68, deriv_coeff_eq_lem_68]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have h₂ : h ∣ derivative (h * h * k) := by
    rw [mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem deg_nat_deg_val_ne_lem (f : BinaryPolynomial) (c : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    (f - C (C c)).Monic ∧ (f - C (C c)).natDegree = f.natDegree := by
  refine ⟨hm.sub_of_left ?_, natDegree_sub_C⟩
  refine (degree_C_le).trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

theorem val_ne_lem_4 (f : BinaryPolynomial) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) (hab : a ≠ b)
    (hs : Smooth2 (f - C (C a))) (v : E) : v ^ 3 ≠ ι (f - C (C a)) / ι (f - C (C b)) := by
  intro core_arithmetic_eq_lem_15176
  obtain ⟨ha, hda⟩ := deg_nat_deg_val_ne_lem f a hm hd
  obtain ⟨hb, -⟩ := deg_nat_deg_val_ne_lem f b hm hd
  set PolynomialRingsNs2238 := f - C (C a)
  set IsNatDegLePred24 := f - C (C b)
  have h_le_hyp_4510 : PolynomialRingsNs2238 ≠ 0 := ha.ne_zero
  have h_eq_hyp_696 : IsNatDegLePred24 ≠ 0 := hb.ne_zero
  have hua : ¬ IsUnit PolynomialRingsNs2238 := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hi, hh⟩ := WfDvdMonoid.exists_irreducible_factor hua h_le_hyp_4510
  have hp : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.1 hi
  have hnb : ¬ h ∣ IsNatDegLePred24 := fun hb' => by
    have hc : h ∣ C (C (b - a)) := by
      have := dvd_sub hh hb'
      simpa [PolynomialRingsNs2238, IsNatDegLePred24, map_sub] using this
    exact hi.not_isUnit (isUnit_of_dvd_unit hc
      (isUnit_C.2 (isUnit_C.2 (sub_ne_zero.2 hab.symm).isUnit)))
  have hsq : ¬ h ^ 2 ∣ PolynomialRingsNs2238 := fun h2 =>
    hi.not_isUnit (core_arithmetic_eq_lem_13820 hs (by simpa [sq] using h2))
  obtain ⟨m, n, hn, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomial) v
  have core_arithmetic_le_lem_1142 : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have h_ne_zero_hyp_2058 : ι n ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).2 core_arithmetic_le_lem_1142
  have h_ne_zero_hyp_914 : ι IsNatDegLePred24 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).2 h_eq_hyp_696
  have key : m ^ 3 * IsNatDegLePred24 = PolynomialRingsNs2238 * n ^ 3 := by
    apply IsFractionRing.injective BinaryPolynomial E
    have e : (algebraMap BinaryPolynomial E m / algebraMap BinaryPolynomial E n) ^ 3 * ι IsNatDegLePred24 = ι PolynomialRingsNs2238 := by
      rw [core_arithmetic_eq_lem_15176, div_mul_cancel₀ _ h_ne_zero_hyp_914]
    simp only [ι] at e h_ne_zero_hyp_2058
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ h_ne_zero_hyp_2058)] at e
    simpa [map_mul, map_pow] using e
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [h_le_hyp_4510, core_arithmetic_le_lem_1142] at key
  have e := congrArg (emultiplicity h) key
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    emultiplicity_eq_zero.2 hnb, (emultiplicity_eq_coe (n := 1)).2 ⟨by simpa using hh, hsq⟩,
    (FiniteMultiplicity.of_prime_left hp hm0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp core_arithmetic_le_lem_1142).emultiplicity_eq_multiplicity] at e
  rw [add_zero, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_inj] at e
  omega

end CombinatoricsGraphNs30
end Arithmetic2.Deduction.RationalValues
