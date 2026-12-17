import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19
import Proofs.NumberField.NumberFieldPlaceIdealMem6
import Proofs.NumberField.NumberFieldPlaceIdeal21
import Proofs.NumberField.NumberFieldPlaceZmod

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem complex_sum_lem_20 (n : ℕ) :
    (aux_sym_193.aux_sym_3132 K n : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) +
        (aux_sym_461 N K n : ℂ) := by
  classical
  rw [← Finset.sum_mul]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have aux_sym_6640 : 1 ≤ k := hk
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [zmod_complex_of_prime_lem_4 (N := N) hp aux_sym_6640]
    by_cases h_step_13302 : p ∣ N
    · have key : aux_sym_193.aux_sym_3132 K (p ^ k) = aux_sym_461 N K (p ^ k) := by
        unfold aux_sym_193.aux_sym_3132 aux_sym_461
        refine finsum_congr fun v => Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        by_cases h : Ideal.absNorm v.asIdeal ^ j = p ^ k
        · have h_step_40064 := mem_of_ideal_prime_lem_3 v hp hj1 h
          have h_step_34140 : (N : 𝓞 K) ∈ v.asIdeal := by
            obtain ⟨m, hm⟩ := h_step_13302
            rw [hm, Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ h_step_40064
          rw [if_pos h, if_pos ⟨h_step_34140, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [if_neg (fun h => h.1 h_step_13302), zero_mul, zero_add, key]
    · have h_step_21078 : aux_sym_461 N K (p ^ k) = 0 := by
        unfold aux_sym_461
        refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rw [if_neg]
        rintro ⟨h_step_34140, h⟩
        exact of_coprime_lem v (mem_of_ideal_prime_lem_3 v hp hj1 h)
          ((Nat.Prime.coprime_iff_not_dvd hp).2 h_step_13302) h_step_34140
      rw [h_step_21078, zmod_log_of_prime_lem (N := N) (K := K) hp h_step_13302 aux_sym_6640, hΛ]
      by_cases ho : orderOf (p : ZMod N) ∣ k
      · rw [if_pos ho, if_pos ⟨h_step_13302, ho⟩]
        push_cast
        ring
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
        push_cast
        ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hK : aux_sym_193.aux_sym_3132 K n = 0 := by
      unfold aux_sym_193.aux_sym_3132
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro h
      exact hn (h ▸ ideal_lem_29 v hj1)
    have h_step_21078 : aux_sym_461 N K n = 0 := by
      unfold aux_sym_461
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hn (h ▸ ideal_lem_29 v hj1)
    rw [hK, h_step_21078, hΛ]
    simp

end aux_sym_956

end AuxNs288
