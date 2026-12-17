module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106

@[expose] public section

namespace AuxNs3019

open Polynomial

private theorem of_poly_eval_lem_7 {g : ℤ[X]} (hg : g.Monic) (aux_sym_8921 : 0 < g.natDegree)
    {d k : ℤ} (h₁ : d ∣ g.eval k) (h₂ : d ∣ g.derivative.eval k) : d ∣ g.discr := by
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative le_rfl
    (natDegree_derivative_le g) (Or.inl aux_sym_8921.ne')
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp aux_sym_8921)
  have aux_sym_398 := congrArg (eval k) hab
  simp only [eval_add, eval_mul, eval_C] at aux_sym_398
  have hd : d ∣ resultant g g.derivative g.natDegree (g.natDegree - 1) :=
    aux_sym_398 ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  rw [hres, hg.leadingCoeff, mul_one] at hd
  exact ((isUnit_neg_one.pow _).dvd_mul_left).mp hd

theorem aux_lem_14726 : polyEvalDef_26 := by
  intro r f g k y hg aux_sym_8921 _ hfr hgf hfg hfy aux_sym_706 p hp hpg h_step_5827
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_step_38245 : ¬ (p : ℤ) ∣ g.derivative.eval k := fun h =>
    h_step_5827 (of_poly_eval_lem_7 hg (by omega) hpg h)
  obtain ⟨φ, h_step_51011, h_step_47058⟩ :
      ∃ φ ∈ UniqueFactorizationMonoid.factors g, (p : ℤ) ∣ φ.eval k := by
    have h := eval_dvd (x := k) (UniqueFactorizationMonoid.factors_prod hg.ne_zero).symm.dvd
    rw [eval_multiset_prod] at h
    obtain ⟨a, ha, hpa⟩ := hp'.exists_mem_multiset_dvd (hpg.trans h)
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨φ, hφ, hpa⟩
  have h_step_19684 := UniqueFactorizationMonoid.irreducible_of_factor φ h_step_51011
  obtain ⟨ψ, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors h_step_51011
  have h_step_9590 : ¬ (p : ℤ) ∣ ψ.eval k := fun h => h_step_38245 <| by
    rw [derivative_mul, eval_add, eval_mul, eval_mul]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left h_step_47058 _)
  have hφψ : IsRelPrime φ ψ :=
    h_step_19684.isRelPrime_iff_not_dvd.mpr fun h => h_step_9590 (h_step_47058.trans (eval_dvd h))
  have h_step_14599 : f ≠ 0 := by rintro rfl; simp at aux_sym_706
  obtain ⟨u, h, h_step_20418, rfl⟩ := WfDvdMonoid.max_power_factor h_step_14599 h_step_19684
  have h_step_33054 : h ∣ ψ ^ r := by
    rw [mul_pow] at hfg
    exact ((h_step_19684.isRelPrime_iff_not_dvd.mpr h_step_20418).symm.pow_right).dvd_of_dvd_mul_left
      ((dvd_mul_left h _).trans hfg)
  have h_step_31336 : ψ ∣ h := (hφψ.symm.pow_right (n := u)).dvd_of_dvd_mul_left
    ((dvd_mul_left ψ φ).trans hgf)
  have aux_sym_8602 : h ≠ 0 := by rintro rfl; simp at aux_sym_706
  have h_step_1004 : φ ≠ 0 := h_step_19684.ne_zero
  have h_step_43690 : ψ ≠ 0 := by rintro rfl; simp at aux_sym_8921
  have h_step_8579 : 0 < φ.natDegree := by
    by_contra! h0
    have hlc := hg.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff, Nat.le_zero.mp h0] at hlc
    exact h_step_19684.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0), isUnit_C]
      exact .of_mul_eq_one _ hlc)
  have hu : 1 ≤ u := by
    by_contra! hu0
    obtain rfl : u = 0 := by omega
    exact h_step_20418 (by simpa using (dvd_mul_right φ ψ).trans hgf)
  have h_step_8533 := natDegree_le_of_dvd h_step_31336 aux_sym_8602
  rw [natDegree_mul h_step_1004 h_step_43690] at aux_sym_8921
  rw [natDegree_mul (pow_ne_zero _ h_step_1004) aux_sym_8602, natDegree_pow] at hfr
  have aux_sym_9599 : u < r := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  rw [eval_mul]
  refine dvd_mul_of_dvd_left ?_ _
  by_contra hp2
  rw [eval_mul, eval_pow] at aux_sym_706 hfy
  have h_step_8811 : φ.eval k ≠ 0 := fun h0 => by simp [h0, zero_pow (by omega : u ≠ 0)] at aux_sym_706
  have hhk : h.eval k ≠ 0 := right_ne_zero_of_mul aux_sym_706
  have hy : y ≠ 0 := ne_zero_pow (by omega) (hfy ▸ aux_sym_706)
  have aux_sym_6589 : padicValInt p (φ.eval k) = 1 := by
    have h1 := (padicValInt_dvd_iff 1 _).mp (by simpa using h_step_47058)
    have h2 := mt (padicValInt_dvd_iff 2 _).mpr hp2
    omega
  have h_step_41484 : padicValInt p (h.eval k) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun hd => h_step_9590 (hp'.dvd_of_dvd_pow (hd.trans (by
      simpa using eval_dvd (x := k) h_step_33054)))
  have aux_sym_5406 (a : ℤ) (n : ℕ) : padicValInt p (a ^ n) = n * padicValInt p a := by
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  have aux_sym_1515 := congrArg (padicValInt p) hfy
  rw [padicValInt.mul (pow_ne_zero _ h_step_8811) hhk, aux_sym_5406, aux_sym_5406, aux_sym_6589, h_step_41484] at aux_sym_1515
  obtain h0 | h0 := (padicValInt p y).eq_zero_or_pos
  · rw [h0, mul_zero] at aux_sym_1515
    omega
  · nlinarith

end AuxNs3019
