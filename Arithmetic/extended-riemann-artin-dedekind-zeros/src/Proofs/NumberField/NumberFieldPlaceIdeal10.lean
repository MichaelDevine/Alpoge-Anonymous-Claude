import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.NumberField.NumberFieldPlaceFinrankLe96
import Proofs.NumberField.NumberFieldPlaceFinrankLe98

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex IsDedekindDomain

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def idealComplexLogDef (c : aux_sym_851 K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) / (Real.log n : ℂ)

private theorem aux_sym_4864 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hpf⟩ := aux_sym_193.ideal_prime_lt_lem v
  rw [hpf]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private theorem ideal_complex_lt_lem_5 (c : aux_sym_851 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : ‖c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hq := aux_sym_4864 v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))
      (by linarith)
  calc _ ≤ 1 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (c.norm_le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact h1

private theorem aux_sym_9793 (c : aux_sym_851 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : 1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := ideal_complex_lt_lem_5 c v s hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

private theorem ideal_complex_lem_9 (c : aux_sym_851 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (k : ℕ) :
    LSeries.term (idealComplexLogDef c v) s (Ideal.absNorm v.asIdeal ^ k) =
      (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k := by
  have hq := aux_sym_4864 v
  rw [LSeries.term_def₀ (by simp [idealComplexLogDef])]
  rcases k with _ | m
  · simp [idealComplexLogDef]
  · have hsum : (∑ j ∈ Finset.Icc 1 (Ideal.absNorm v.asIdeal ^ (m + 1)),
        if Ideal.absNorm v.asIdeal ^ j = Ideal.absNorm v.asIdeal ^ (m + 1) then
          c.toFun v.asIdeal ^ j * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        c.toFun v.asIdeal ^ (m + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Finset.sum_eq_single (m + 1)]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Nat.pow_right_injective hq h) hb
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Icc]
        exact ⟨by omega, (Nat.lt_pow_self (by omega)).le⟩
    have aux_sym_5417 : (Real.log ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℝ) : ℂ) =
        ((m : ℂ) + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlq : (Real.log (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    have hcp : ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rw [idealComplexLogDef, hsum, aux_sym_5417, hcp, mul_pow, Nat.cast_succ]
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

private theorem aux_sym_9666 (c : aux_sym_851 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : LSeriesSummable (idealComplexLogDef c v) s ∧
      LSeries (idealComplexLogDef c v) s =
        -Complex.log (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have hq := aux_sym_4864 v
  have hinj : Function.Injective (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) :=
    Nat.pow_right_injective hq
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k),
      LSeries.term (idealComplexLogDef c v) s n = 0 := by
    intro n hn
    rw [LSeries.term_def₀ (by simp [idealComplexLogDef]), idealComplexLogDef, Finset.sum_eq_zero, zero_div, zero_mul]
    intro j _
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨j, h⟩ hn
  have hcomp : (LSeries.term (idealComplexLogDef c v) s) ∘ (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) =
      fun k : ℕ ↦ (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k :=
    funext (ideal_complex_lem_9 c v s)
  have hz := Complex.hasSum_taylorSeries_neg_log (ideal_complex_lt_lem_5 c v s hs)
  rw [← hcomp] at hz
  refine ⟨(hinj.summable_iff hsupp).mp hz.summable, ?_⟩
  rw [LSeries, ← hinj.tsum_eq (fun n hn ↦ ?_)]
  · exact hz.tsum_eq
  · by_contra h
    exact hn (hsupp n h)

private theorem complex_log_mem_of_ideal_lem (c : aux_sym_851 K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal) (n : ℕ) :
    (if ∀ ℓ ∈ T, ¬ ℓ ∣ n then 0 else c.aux_sym_184 n / (Real.log n : ℂ)) =
      ∑ v ∈ P, idealComplexLogDef c v n := by
  split_ifs with H
  · symm
    refine Finset.sum_eq_zero fun v aux_sym_6589 ↦ ?_
    obtain ⟨ℓ, h_step_4710, h_step_7147⟩ := (hP v).1 aux_sym_6589
    rw [idealComplexLogDef, Finset.sum_eq_zero, zero_div]
    intro k hk
    rw [ite_eq_right_iff]
    intro hk'
    have aux_sym_6640 := (Finset.mem_Icc.1 hk).1
    exact absurd (hk' ▸ dvd_pow h_step_7147 (by omega)) (H ℓ h_step_4710)
  · push Not at H
    obtain ⟨ℓ, h_step_4710, h_step_22286⟩ := H
    rw [aux_sym_851.aux_sym_184, finsum_eq_sum_of_support_subset _ (s := P) ?_, Finset.sum_div]
    · rfl
    intro v aux_sym_6589
    rw [Function.mem_support] at aux_sym_6589
    obtain ⟨k, hk, aux_sym_6142⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589
    have aux_sym_11025 : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact aux_sym_6142 (by simp [h])
    rw [Finset.mem_coe, hP]
    obtain ⟨p, f, hp, hf, hpf⟩ := aux_sym_193.ideal_prime_lt_lem v
    have h1 : ℓ ∣ (p ^ f) ^ k := by rw [← hpf, aux_sym_11025]; exact h_step_22286
    have aux_sym_2101 : ℓ = p :=
      (Nat.prime_dvd_prime_iff_eq (hT ℓ h_step_4710) hp).1
        ((hT ℓ h_step_4710).dvd_of_dvd_pow ((hT ℓ h_step_4710).dvd_of_dvd_pow h1))
    refine ⟨ℓ, h_step_4710, ?_⟩
    rw [hpf, aux_sym_2101]
    exact dvd_pow_self p hf.ne'

private theorem complex_log_lem_3 (c : aux_sym_851 K) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.aux_sym_184 n / (Real.log n : ℂ)) s := by
  have hΛ : Summable fun n ↦ ‖LSeries.term c.aux_sym_184 s n‖ :=
    summable_norm_iff.mpr (c.aux_sym_3772 hs)
  show Summable (LSeries.term _ s)
  refine Summable.of_norm_bounded (hΛ.div_const (Real.log 2)) fun n ↦ ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [LSeries.term]
    all_goals positivity
  · have aux_sym_1930 : n ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero aux_sym_1930, LSeries.term_of_ne_zero aux_sym_1930]
    have h_step_4637 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have aux_sym_7560 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show c.aux_sym_184 n        / (Real.log n : ℂ) / (n : ℂ) ^ s =
      (c.aux_sym_184 n / (n         : ℂ) ^ s) * ((Real.log n : ℝ) : ℂ)⁻¹ by ring]
    rw [norm_mul, norm_inv,     Complex.norm_real, Real.norm_of_nonneg h_step_4637.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.log_pos (by norm_num)) aux_sym_7560) (norm_nonneg _)

theorem complex_deriv_ne_zero_of_prime_lem (c : aux_sym_851 K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ (∀ s : ℂ, 0 < s.re → A s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → A s * c.complexCoeffDef s =
        exp (LSeries (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.aux_sym_184 n / (Real.log n : ℂ) else 0)
          s) := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 K) | ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal}.Finite := by
    refine Set.Finite.subset (T.finite_toSet.biUnion
      (t := fun ℓ ↦ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}})
      fun ℓ hℓ ↦ Ideal.finite_factors (by simp [(hT ℓ hℓ).ne_zero])) ?_
    rintro v ⟨ℓ, h_step_4710, h_step_7147⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, h_step_4710, ?_⟩
    show v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨p, f, hp, hf, hpf⟩ := aux_sym_193.ideal_prime_lt_lem v
    have aux_sym_2101 : ℓ = p := (Nat.prime_dvd_prime_iff_eq (hT ℓ h_step_4710) hp).1
      ((hT ℓ h_step_4710).dvd_of_dvd_pow (hpf ▸ h_step_7147))
    have hmem := Ideal.absNorm_mem v.asIdeal
    rw [hpf, Nat.cast_pow] at hmem
    rw [aux_sym_2101]
    exact v.isPrime.mem_of_pow_mem f hmem
  set P := hfin.toFinset with h_step_45036
  have hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal := fun v ↦ by
    rw [h_step_45036, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun s ↦ ∏ v ∈ P, (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)),
    ?_, ?_, ?_⟩
  · refine Differentiable.fun_finsetProd fun v _ ↦ ?_
    have aux_sym_2439 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      have := aux_sym_4864 v
      exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl aux_sym_2439)))
  · intro s hs
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ aux_sym_9793 c v s hs
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [c.aux_sym_7053 hs]
    have aux_sym_3593 := complex_log_lem_3 c s hs
    have h_step_8029 : ∀ v ∈ P, LSeriesSummable (idealComplexLogDef c v) s :=
      fun v _ ↦ (aux_sym_9666 c v s hs0).1
    have hrS : LSeriesSummable (∑ v ∈ P, idealComplexLogDef c v) s := LSeriesSummable.sum h_step_8029
    have hfg : (fun n ↦ c.aux_sym_184 n / (Real.log n : ℂ)) =
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.aux_sym_184 n / (Real.log n : ℂ) else 0) +
          ∑ v ∈ P, idealComplexLogDef c v := by
      funext n
      rw [Pi.add_apply, Finset.sum_apply, ← complex_log_mem_of_ideal_lem c T hT P hP n]
      split_ifs <;> simp
    have h_step_2469 : LSeriesSummable
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.aux_sym_184 n / (Real.log n : ℂ) else 0) s := by
      have := aux_sym_3593.sub hrS
      rw [hfg, add_sub_cancel_right] at this
      exact this
    rw [hfg, LSeries_add h_step_2469 hrS, LSeries_sum h_step_8029, Complex.exp_add, Complex.exp_sum]
    have hloc : ∀ v ∈ P, exp (LSeries (idealComplexLogDef c v) s) =
        (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      intro v _
      rw [(aux_sym_9666 c v s hs0).2, Complex.exp_neg, Complex.exp_log
        (aux_sym_9793 c v s hs0)]
    rw [Finset.prod_congr rfl hloc, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (aux_sym_9793 c v s hs0), mul_one]

end

end AuxNs288.AuxNs3937
