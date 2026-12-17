import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19
import Proofs.NumberField.NumberFieldPlaceComplexEq6

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma aux_lem_31825 (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h0
  exact (Ideal.finite_factors hI).subset fun v aux_sym_6589 => Ideal.dvd_span_singleton.mpr aux_sym_6589

private lemma aux_sym_4864 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma aux_sym_213 (N : ℕ) (hN : N ≠ 0) (n : ℕ) :
    (aux_sym_461 N K n : ℂ) / (Real.log n : ℂ) =
      ∑ v ∈ (aux_lem_31825 (K := K) N hN).toFinset, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  classical
  have hB := aux_lem_31825 (K := K) N hN
  unfold aux_sym_461
  rw [finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    have h_step_54789 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp aux_sym_6589
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have aux_sym_6640 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · rw [ite_eq_left ⟨h_step_54789, h⟩, ite_eq_left h]
      subst h
      have h2 := aux_sym_4864 v
      have hlt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
      have aux_sym_5417 : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Real.log_pos hlt).ne'
      have h_step_55170 : ((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr aux_sym_5417
      have aux_sym_6142 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
      simp
  · intro v aux_sym_6589
    rw [Set.Finite.coe_toFinset]
    by_contra h_step_47838
    exact aux_sym_6589 (Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => h_step_47838 h'.1)

private lemma ideal_complex_eq_lem_7 (N : ℕ) (hN : N ≠ 0) :
    (fun n : ℕ ↦ (aux_sym_461 N K n : ℂ) / (Real.log n : ℂ)) =
      ∑ v ∈ (aux_lem_31825 (K := K) N hN).toFinset, fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  funext n
  rw [Finset.sum_apply]
  exact aux_sym_213 N hN n

theorem complex_log_lem_2 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n ↦ (aux_sym_461 N K n : ℂ) / (Real.log n : ℂ)) s := by
  rw [ideal_complex_eq_lem_7 N hN]
  exact LSeriesSummable.sum fun v _ => (complex_log_eq_lem_2 (aux_sym_4864 v) hs).summable

open scoped Classical in
theorem ideal_complex_mem_lem_2 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun n ↦ (aux_sym_461 N K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0 := by
  have hB := aux_lem_31825 (K := K) N hN
  rw [ideal_complex_eq_lem_7 N hN,
    LSeries_sum fun v _ => (complex_log_eq_lem_2 (aux_sym_4864 v) hs).summable,
    finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    have h_step_54789 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp aux_sym_6589
    rw [ite_eq_left h_step_54789]
    exact (complex_log_eq_lem_2 (aux_sym_4864 v) hs).tsum_eq
  · intro v aux_sym_6589
    rw [Set.Finite.coe_toFinset]
    by_contra h_step_47838
    exact aux_sym_6589 (ite_eq_right h_step_47838)

end aux_sym_956

end AuxNs288
