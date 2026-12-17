module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial

namespace aux_sym_280

theorem coeff_eq_lem_195 (G : aux_sym_3199) (n : ℕ) : (aux_decl_278 G).coeff n = derivative (G.coeff n) := by
  simp only [aux_decl_278, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem aux_eq_lem_13450 (p q : aux_sym_3199) : aux_decl_278 (p * q) = aux_decl_278 p * q + p * aux_decl_278 q := by
  ext1 n
  simp only [coeff_eq_lem_195, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem aux_lem_17861 {G h : aux_sym_3199} (hs : auxDef_101 G) (hd : h * h ∣ G) : IsUnit h := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨p, q, r, e⟩ := hs
  refine isUnit_of_dvd_one ?_
  rw [← e]
  have h₁ : h ∣ aux_decl_278 (h * h * k) := by
    rw [mul_assoc, aux_eq_lem_13450, aux_eq_lem_13450]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have h₂ : h ∣ derivative (h * h * k) := by
    rw [mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem poly_lem_151 (f : aux_sym_3199) (c : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    (f - C (C c)).Monic ∧ (f - C (C c)).natDegree = f.natDegree := by
  refine ⟨hm.sub_of_left ?_, natDegree_sub_C⟩
  refine (degree_C_le).trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

theorem aux_ne_lem_132 (f : aux_sym_3199) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) (hab : a ≠ b)
    (hs : auxDef_101 (f - C (C a))) (v : E) : v ^ 3 ≠ ι (f - C (C a)) / ι (f - C (C b)) := by
  intro aux_sym_6589
  obtain ⟨ha, hda⟩ := poly_lem_151 f a hm hd
  obtain ⟨hb, -⟩ := poly_lem_151 f b hm hd
  set aux_sym_10526 := f - C (C a)
  set aux_sym_10304 := f - C (C b)
  have h_step_16401 : aux_sym_10526 ≠ 0 := ha.ne_zero
  have h_step_4260 : aux_sym_10304 ≠ 0 := hb.ne_zero
  have hua : ¬ IsUnit aux_sym_10526 := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hi, hh⟩ := WfDvdMonoid.exists_irreducible_factor hua h_step_16401
  have hp : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.1 hi
  have hnb : ¬ h ∣ aux_sym_10304 := fun hb' => by
    have hc : h ∣ C (C (b - a)) := by
      have := dvd_sub hh hb'
      simpa [aux_sym_10526, aux_sym_10304, map_sub] using this
    exact hi.not_isUnit (isUnit_of_dvd_unit hc
      (isUnit_C.2 (isUnit_C.2 (sub_ne_zero.2 hab.symm).isUnit)))
  have hsq : ¬ h ^ 2 ∣ aux_sym_10526 := fun h2 =>
    hi.not_isUnit (aux_lem_17861 hs (by simpa [sq] using h2))
  obtain ⟨m, n, hn, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_3199) v
  have aux_sym_1930 : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have h_step_55591 : ι n ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).2 aux_sym_1930
  have h_step_25460 : ι aux_sym_10304 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).2 h_step_4260
  have key : m ^ 3 * aux_sym_10304 = aux_sym_10526 * n ^ 3 := by
    apply IsFractionRing.injective aux_sym_3199 E
    have e : (algebraMap aux_sym_3199 E m / algebraMap aux_sym_3199 E n) ^ 3 * ι aux_sym_10304 = ι aux_sym_10526 := by
      rw [aux_sym_6589, div_mul_cancel₀ _ h_step_25460]
    simp only [ι] at e h_step_55591
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ h_step_55591)] at e
    simpa [map_mul, map_pow] using e
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [h_step_16401, aux_sym_1930] at key
  have e := congrArg (emultiplicity h) key
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    emultiplicity_eq_zero.2 hnb, (emultiplicity_eq_coe (n := 1)).2 ⟨by simpa using hh, hsq⟩,
    (FiniteMultiplicity.of_prime_left hp hm0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp aux_sym_1930).emultiplicity_eq_multiplicity] at e
  rw [add_zero, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_inj] at e
  omega

end aux_sym_280
end aux_sym_5167.AuxNs288.AuxNs2543
