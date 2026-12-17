module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem eq_of_prime_lem_46 {p : ℕ} (hp : p.Prime) (A B : ℤ) :
    auxDef_13015 p A B = (aux_sym_2112 A B).natAbs.factorization p := by
  rw [auxDef_13015, padicValInt, Nat.factorization_def _ hp]

private theorem iff_of_prime_lem_6 {A B : ℤ} {p : ℕ} (hp : p.Prime) (hD : aux_sym_2112 A B ≠ 0)
    (k : ℕ) : (p : ℤ) ^ k ∣ aux_sym_2112 A B ↔ k ≤ auxDef_13015 p A B := by
  rw [eq_of_prime_lem_46 hp, ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hD),
    ← Int.natCast_dvd, Nat.cast_pow]

private theorem aux_lem_9063 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ aux_sym_2112 A B) : (p : ℤ) ∣ B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_step_12757 : (p : ℤ) ∣ 27 * B ^ 2 := by
    simpa [aux_sym_2112] using dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)
  rcases hpz.dvd_or_dvd h_step_12757 with h | h
  · have h_step_19903 : p ∣ 3 ^ 3 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h_step_19903)
    omega
  · exact hpz.dvd_of_dvd_pow h

private theorem le_of_prime_lem_45 {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : aux_sym_2112 A B ≠ 0) : auxDef_1166 p A B ≤ auxDef_13015 p A B := by
  unfold auxDef_1166
  split_ifs with h5 h_step_5827 hA
  · exact Nat.zero_le _
  · rw [← iff_of_prime_lem_6 hp hD]
    have hB := aux_lem_9063 hp (not_lt.mp h5) hA h_step_5827
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by norm_num)).trans
      (pow_dvd_pow_of_dvd hA 3)) 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)
  · rwa [← iff_of_prime_lem_6 hp hD, pow_one]
  · exact Nat.zero_le _

private theorem eq_of_prime_lem_93 {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : aux_sym_2112 A B ≠ 0) :
    (aux_sym_9248 A B).factorization p = auxDef_1166 p A B := by
  have hN : (aux_sym_2112 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have aux_sym_5406 (q : ℕ) : (if (q : ℤ) ∣ A then q ^ 2 else q) = q ^ (if (q : ℤ) ∣ A then 2 else 1) := by
    split_ifs <;> simp
  have hprime {q : ℕ} (hq : q ∈ (aux_sym_2112 A B).natAbs.primeFactors.filter (5 ≤ ·)) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [aux_sym_9248, Finset.prod_congr rfl fun q _ => aux_sym_5406 q,
    Nat.factorization_prod fun q hq => pow_ne_zero _ (hprime hq).ne_zero, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun q hq => by rw [(hprime hq).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']
  simp only [auxDef_1166, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hN, not_false_eq_true,
    and_true, Int.natCast_dvd, hp, true_and]
  by_cases h5 : p < 5
  · have h_step_5302 : ¬ 5 ≤ p := by omega
    simp [h5, h_step_5302]
  · simp [h5, not_lt.mp h5]

private theorem aux_lem_17778 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) :
    aux_sym_9248 A B ∣ (aux_sym_2112 A B).natAbs := by
  have hN' : aux_sym_9248 A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
      split_ifs <;> positivity
  refine (Nat.factorization_le_iff_dvd hN' (Int.natAbs_ne_zero.mpr hD)).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [eq_of_prime_lem_93 hp hD, ← eq_of_prime_lem_46 hp]
    exact le_of_prime_lem_45 hp hD
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem iff_of_prime_lem_21 {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ^ 3 ∣ m ^ 2 ↔ p ^ 2 ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm), hp.pow_dvd_iff_le_factorization hm,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem iff_of_prime_lem_15 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) : (p : ℤ) ^ 3 ∣ aux_sym_2112 A B ↔ (p : ℤ) ^ 2 ∣ B := by
  rw [aux_sym_2112, dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA 3) 4)]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  have hcop : (p ^ 3).Coprime 27 :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega) |>.pow_right 3)
  rw [← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_mul,
    Int.natAbs_pow, show Int.natAbs 27 = 27 from rfl, hcop.dvd_mul_left,
    iff_of_prime_lem_21 hp (Int.natAbs_ne_zero.mpr hB)]

private theorem iff_of_prime_lem_14 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hD : aux_sym_2112 A B ≠ 0) : auxDef_9249 p A B ↔ 1 ≤ auxDef_9711 p A B := by
  have hdvd := iff_of_prime_lem_6 hp hD
  have hnot : ¬ p < 5 := by omega
  simp only [auxDef_9249, auxDef_9711, auxDef_1166, hnot, false_or, ↓reduceIte]
  by_cases h_step_5827 : (p : ℤ) ∣ aux_sym_2112 A B
  · have h1 := (hdvd 1).mp (by rwa [pow_one])
    by_cases hA : (p : ℤ) ∣ A
    · have h2 : (p : ℤ) ^ 2 ∣ aux_sym_2112 A B := by
        have := le_of_prime_lem_45 hp hD
        simp only [auxDef_1166, hnot, h_step_5827, hA, ↓reduceIte] at this
        exact (hdvd 2).mpr this
      simp only [h_step_5827, hA, ↓reduceIte, h2, true_and, forall_const, ← iff_of_prime_lem_15 hp h5 hA,
        hdvd]
      omega
    · simp only [h_step_5827, hA, ↓reduceIte, IsEmpty.forall_iff, and_true, hdvd]
      omega
  · have h0 : auxDef_13015 p A B = 0 := by
      by_contra h
      have h1 := (hdvd 1).mpr (by omega)
      rw [pow_one] at h1
      exact h_step_5827 h1
    simp only [h_step_5827, ↓reduceIte, h0]
    exact iff_of_false (fun h => h_step_5827 (dvd_of_mul_right_dvd (by simpa [pow_two] using h.1)))
      (by omega)

theorem aux_lem_16017 : primeDef_159 := by
  intro A B hD
  have hdvd := aux_lem_17778 hD
  refine ⟨Nat.mul_div_cancel' hdvd, fun p hp => ⟨?_, Nat.sub_add_cancel
    (le_of_prime_lem_45 hp hD), eq_of_prime_lem_93 hp hD,
    fun h5 => iff_of_prime_lem_14 hp h5 hD⟩⟩
  rw [auxDef_5920, Nat.factorization_div hdvd, Finsupp.tsub_apply,
    eq_of_prime_lem_93 hp hD, ← eq_of_prime_lem_46 hp, auxDef_9711]

end AuxNs3019.AuxNs531
