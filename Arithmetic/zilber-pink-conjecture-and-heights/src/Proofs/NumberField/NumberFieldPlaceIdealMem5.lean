import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19
import Proofs.NumberField.NumberFieldPlaceIdealMem7

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma aux_lem_31825 (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors h0).subset ?_
  intro v aux_sym_6589
  exact Ideal.dvd_span_singleton.mpr aux_sym_6589

private lemma ideal_lt_lem (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

private lemma ideal_complex_lt_lem (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h1 := ideal_lt_lem v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast h1
  · rw [Complex.neg_re]; linarith

private lemma ideal_complex_ne_zero_lem (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have := ideal_complex_lt_lem v hs
  rw [h', norm_one] at this
  exact lt_irrefl _ this

private lemma ideal_complex_eq_lem_4 (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    aux_sym_8698 N K s = ∏ v ∈ (aux_lem_31825 (K := K) N hN).toFinset,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  unfold aux_sym_8698
  rw [finprod_eq_prod_of_mulSupport_subset (s := (aux_lem_31825 (K := K) N hN).toFinset)]
  · apply Finset.prod_congr rfl
    intro v aux_sym_6589
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using aux_sym_6589
    simp only [hv', ↓reduceIte]
  · intro v aux_sym_6589
    simp only [Function.mem_mulSupport] at aux_sym_6589
    have aux_sym_6589 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at aux_sym_6589
    rw [Set.Finite.coe_toFinset]
    exact aux_sym_6589

open scoped Classical in
private lemma ideal_complex_mem_lem (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0) =
      ∑ v ∈ (aux_lem_31825 (K := K) N hN).toFinset,
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  rw [finsum_eq_sum_of_support_subset (s := (aux_lem_31825 (K := K) N hN).toFinset)]
  · apply Finset.sum_congr rfl
    intro v aux_sym_6589
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using aux_sym_6589
    simp only [hv', ↓reduceIte]
  · intro v aux_sym_6589
    simp only [Function.mem_support] at aux_sym_6589
    have aux_sym_6589 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at aux_sym_6589
    rw [Set.Finite.coe_toFinset]
    exact aux_sym_6589

theorem complex_exp_lem_22 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    aux_sym_8698 N K s =
      exp (-LSeries (fun n ↦ (aux_sym_461 N K n : ℂ) / (Real.log n : ℂ)) s) := by
  classical
  rw [ideal_complex_mem_lem_2 hN hs, ideal_complex_mem_lem N hN s, ideal_complex_eq_lem_4 N hN s,
    Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Complex.exp_log (ideal_complex_ne_zero_lem v hs)]

theorem complex_deriv_lem_137 {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (aux_sym_8698 N K) := by
  have h : aux_sym_8698 N K = ∏ v ∈ (aux_lem_31825 (K := K) N hN).toFinset,
      (fun s : ℂ ↦ 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply, ideal_complex_eq_lem_4 N hN s]
  rw [h]
  apply Differentiable.finsetProd
  intro v _
  have aux_sym_8036 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := ideal_lt_lem v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl aux_sym_8036))

theorem ne_zero_of_complex_lem_13 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) : aux_sym_8698 N K s ≠ 0 := by
  rw [complex_exp_lem_22 hN hs]
  exact Complex.exp_ne_zero _

end aux_sym_956

end AuxNs288
