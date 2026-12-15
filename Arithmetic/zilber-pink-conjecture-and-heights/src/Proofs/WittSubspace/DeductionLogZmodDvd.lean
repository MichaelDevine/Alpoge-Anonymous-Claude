import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.WittSubspace.DeductionIdealMemPrime
import Proofs.ArtinGalois.DeductionIdealNormIdealPart6
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart8

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem log_zmod_dvd_of_prime_lem {p k : ℕ} (hp : p.Prime) (h_dvd_hyp_62 : ¬ p ∣ N)
    (hk : 1 ≤ k) :
    ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K (p ^ k) =
      if orderOf (p : ZMod N) ∣ k then (N.totient : ℝ) * Real.log p else 0 := by
  classical
  have hcard := prime_spectrum_ideal_mem_of_prime_lem_2 (K := K) hp h_dvd_hyp_62
  set f := orderOf (p : ZMod N) with hf
  have h_le_hyp_7034 : 0 < N.totient := Nat.totient_pos.mpr (NeZero.pos N)
  have core_arithmetic_eq_zero_lem_46 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, mul_zero] at hcard; omega
    · exact h
  have hS : Set.Finite {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} := by
    apply Set.finite_of_ncard_ne_zero
    intro h0
    rw [h0, zero_mul] at hcard
    omega
  have hinner : ∀ v : HeightOneSpectrum (𝓞 K),
      (∑ j ∈ Finset.Icc 1 (p ^ k), if Ideal.absNorm v.asIdeal ^ j = p ^ k then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
        if (p : 𝓞 K) ∈ v.asIdeal then (if f ∣ k then (f : ℝ) * Real.log p else 0) else 0 := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : (p : 𝓞 K) ∈ v.asIdeal
    · rw [if_pos core_arithmetic_eq_lem_15176]
      have hN : Ideal.absNorm v.asIdeal = p ^ f := ideal_norm_ideal_eq_of_prime_spectrum_lem_28 v hp h_dvd_hyp_62 core_arithmetic_eq_lem_15176
      rw [hN]
      have key : ∀ j, (p ^ f) ^ j = p ^ k ↔ f * j = k := fun j => by
        rw [← pow_mul]; exact (Nat.pow_right_injective hp.two_le).eq_iff
      simp_rw [key]
      split_ifs with h_inj_hyp_240
      · obtain ⟨m, rfl⟩ := h_inj_hyp_240
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
        rw [Finset.sum_eq_single m]
        · rw [if_pos rfl]; push_cast; rw [Real.log_pow]
        · intro j _ hj
          rw [if_neg]
          intro h
          exact hj (Nat.eq_of_mul_eq_mul_left core_arithmetic_eq_zero_lem_46 h)
        · intro hm'
          exfalso
          apply hm'
          rw [Finset.mem_Icc]
          refine ⟨hm, ?_⟩
          calc m ≤ p ^ m := (Nat.lt_pow_self hp.one_lt).le
            _ ≤ p ^ (f * m) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left m core_arithmetic_eq_zero_lem_46)
      · apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h
        exact h_inj_hyp_240 ⟨j, h.symm⟩
    · rw [if_neg core_arithmetic_eq_lem_15176]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro h
      exact core_arithmetic_eq_lem_15176 (ideal_mem_of_prime_spectrum_ideal_norm_lem v hp (Finset.mem_Icc.mp hj).1 h)
  rw [ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6, finsum_congr hinner]
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => if f ∣ k then (f : ℝ) * Real.log p else 0)
      (fun v core_arithmetic_eq_lem_15176 => if_pos (show (p : 𝓞 K) ∈ v.asIdeal from (Set.Finite.mem_toFinset hS).mp core_arithmetic_eq_lem_15176))]
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]
    split_ifs with h_inj_hyp_240
    · rw [← mul_assoc]
      have hc : (({v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard : ℕ) : ℝ) * (f : ℝ) =
          (N.totient : ℝ) := by exact_mod_cast hcard
      rw [hc]
    · simp
  · intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact core_arithmetic_eq_lem_15176 (if_neg h)


end SchemeSetting

end Deduction
