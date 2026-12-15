import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.WittSubspace.DeductionIdealMemPrime
import Proofs.WittSubspace.DeductionLogZmodDvd
import Proofs.ZetaLSeries.DeductionZmodDvdPrime

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem zeta_lseries_prop_of_sum_lem (n : ℕ) :
    (ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) +
        (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) := by
  classical
  rw [← Finset.sum_mul]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have schemes_curves_mem_lem_272 : 1 ≤ k := hk
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [zmod_dvd_of_prime_sum_lem (N := N) hp schemes_curves_mem_lem_272]
    by_cases h_dvd_hyp_62 : p ∣ N
    · have key : ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K (p ^ k) = primeSpectrumIdealNormIdealDef_2 N K (p ^ k) := by
        unfold ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 primeSpectrumIdealNormIdealDef_2
        refine finsum_congr fun v => Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        by_cases h : Ideal.absNorm v.asIdeal ^ j = p ^ k
        · have h_step_hyp_45388 := ideal_mem_of_prime_spectrum_ideal_norm_lem v hp hj1 h
          have h_step_hyp_38658 : (N : 𝓞 K) ∈ v.asIdeal := by
            obtain ⟨m, hm⟩ := h_dvd_hyp_62
            rw [hm, Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ h_step_hyp_45388
          rw [if_pos h, if_pos ⟨h_step_hyp_38658, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [if_neg (fun h => h.1 h_dvd_hyp_62), zero_mul, zero_add, key]
    · have h_step_hyp_23802 : primeSpectrumIdealNormIdealDef_2 N K (p ^ k) = 0 := by
        unfold primeSpectrumIdealNormIdealDef_2
        refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rw [if_neg]
        rintro ⟨h_step_hyp_38658, h⟩
        exact ideal_prop_of_prime_spectrum_lem_2 v (ideal_mem_of_prime_spectrum_ideal_norm_lem v hp hj1 h)
          ((Nat.Prime.coprime_iff_not_dvd hp).2 h_dvd_hyp_62) h_step_hyp_38658
      rw [h_step_hyp_23802, log_zmod_dvd_of_prime_lem (N := N) (K := K) hp h_dvd_hyp_62 schemes_curves_mem_lem_272, hΛ]
      by_cases ho : orderOf (p : ZMod N) ∣ k
      · rw [if_pos ho, if_pos ⟨h_dvd_hyp_62, ho⟩]
        push_cast
        ring
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
        push_cast
        ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hK : ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n = 0 := by
      unfold ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro h
      exact hn (h ▸ ideal_norm_ideal_prop_of_prime_spectrum_lem v hj1)
    have h_step_hyp_23802 : primeSpectrumIdealNormIdealDef_2 N K n = 0 := by
      unfold primeSpectrumIdealNormIdealDef_2
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hn (h ▸ ideal_norm_ideal_prop_of_prime_spectrum_lem v hj1)
    rw [hK, h_step_hyp_23802, hΛ]
    simp

end SchemeSetting

end Deduction
