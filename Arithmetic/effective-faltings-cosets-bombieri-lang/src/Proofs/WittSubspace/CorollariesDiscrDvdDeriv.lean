module

public import Proofs.ArtinGalois.CorollariesDefsPrimeSpectrumIdeal

@[expose] public section

namespace Corollaries

open Polynomial

private theorem discr_dvd_of_deriv_nat_deg_lem {g : ℤ[X]} (hg : g.Monic) (IsPolyCoeffNatDegLePred6 : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl IsPolyCoeffNatDegLePred6.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp IsPolyCoeffNatDegLePred6)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    matrix_linear_eq_of_mvpoly_poly_lem_12 ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem prime_eq_lem_118 : IsDiscrNatDegNeZeroPred4 := by
  intro r f g k y hg IsPolyCoeffNatDegLePred6 _ hfr hgf hfg hfy core_arithmetic_eq_zero_lem_46 p hp hpg h_nat_deg_hyp
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_dvd_hyp_164 : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    h_nat_deg_hyp (discr_dvd_of_deriv_nat_deg_lem hg (by omega) hpg h)
  obtain ⟨φ, h_mem_hyp_3958, h_step_hyp_53158⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have h_irred_hyp_42 := UniqueFactorizationMonoid.irreducible_of_factor φ h_mem_hyp_3958
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors h_mem_hyp_3958
  have h_eq_hyp_1662 : ¬ (p : ℤ) ∣ ψ.eval k := fun h => h_dvd_hyp_164 <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left h_step_hyp_53158 _)
  have hφψ : IsRelPrime φ ψ :=
    h_irred_hyp_42.isRelPrime_iff_not_dvd.mpr fun h => h_eq_hyp_1662 (h_step_hyp_53158.trans (eval_dvd h))
  have h_ne_zero_hyp_494 : f ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_zero_lem_46
  obtain ⟨u, h, h_ne_zero_hyp_700, rfl⟩ := WfDvdMonoid.max_power_factor h_ne_zero_hyp_494 h_irred_hyp_42
  have h_dvd_hyp_142 : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((h_irred_hyp_42.isRelPrime_iff_not_dvd.mpr h_ne_zero_hyp_700).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have h_integrable_hyp_106 : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_zero_lem_46
  have h_ne_zero_hyp_34 : φ ≠ 0 := h_irred_hyp_42.ne_zero
  have h_ne_zero_hyp_1598 : ψ ≠ 0 := by rintro rfl; simp at IsPolyCoeffNatDegLePred6
  have h_nat_deg_lt_hyp_6 : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact h_irred_hyp_42.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact h_ne_zero_hyp_700 (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have h_nat_deg_eq_hyp_4 := natDegree_le_of_dvd h_integrable_hyp_106 infPlaceFinPlaceDiscrDef
  rw [natDegree_mul h_ne_zero_hyp_34 h_ne_zero_hyp_1598] at IsPolyCoeffNatDegLePred6
  rw [natDegree_mul (pow_ne_zero _ h_ne_zero_hyp_34) infPlaceFinPlaceDiscrDef, natDegree_pow] at hfr
  have complex_analytic_ne_zero_lem_68 : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at core_arithmetic_eq_zero_lem_46 hfy
  have h_eq_hyp_1516 : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at core_arithmetic_eq_zero_lem_46
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul core_arithmetic_eq_zero_lem_46
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ core_arithmetic_eq_zero_lem_46)
  have core_arithmetic_eq_lem_15176 : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using h_step_hyp_53158)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have h_step_hyp_46954 : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => h_eq_hyp_1662 (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) h_dvd_hyp_142)))
  have deriv_coeff_nat_deg_le_lem_6 (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have zmodDef_48 := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ h_eq_hyp_1516) hhk, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, core_arithmetic_eq_lem_15176, h_step_hyp_46954] at zmodDef_48
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at zmodDef_48
    omega
  · nlinarith

end Corollaries
