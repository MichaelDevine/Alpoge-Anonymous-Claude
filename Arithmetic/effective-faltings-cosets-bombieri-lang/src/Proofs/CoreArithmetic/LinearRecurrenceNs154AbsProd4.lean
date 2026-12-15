module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154

namespace CoreArithmeticNs3792

open ArithmeticFunction

def absProdDef_4 (k m : ℕ) : ℕ := ∏ p ∈ m.primeFactors with p ^ k ∣ m, p

theorem abs_mem_lem_58 (k m : ℕ) :
    (absProdDef_4 k m).primeFactors = {p ∈ m.primeFactors | p ^ k ∣ m} :=
  Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1

theorem prime_prod_ne_zero_lem (k m : ℕ) : absProdDef_4 k m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).ne_zero

theorem prod_mem_of_prime_lem_10 {k m : ℕ} (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime)
    (hdvd : ∀ p ∈ s, p ^ k ∣ m) : ∏ p ∈ s, p ^ k ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : (a ^ k).Coprime (∏ p ∈ s, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ ?_
      refine (Nat.coprime_primes (hprime a (Finset.mem_insert_self a s))
        (hprime p (Finset.mem_insert_of_mem hp))).2 ?_
      rintro rfl
      exact ha hp
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

theorem core_arithmetic_ne_zero_lem_232 (k m : ℕ) : absProdDef_4 k m ^ k ∣ m := by
  unfold absProdDef_4
  rw [← Finset.prod_pow]
  exact prod_mem_of_prime_lem_10 _ (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
    (fun _ hp => (Finset.mem_filter.1 hp).2)

theorem core_arithmetic_dvd_lem_160 {k m d : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) (hd : Squarefree d)
    (hdk : d ^ k ∣ m) : d ∣ absProdDef_4 k m := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  have hpk : p ^ k ∣ m := (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k).trans hdk
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, ?_, hm⟩, hpk⟩
  exact (dvd_pow_self p (by omega)).trans hpk

theorem prime_dvd_lem_4 {k m : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) :
    absProdDef_4 k m = 1 ↔ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m := by
  have h := abs_mem_lem_58 k m
  constructor
  · intro h1 p hp hpk
    have hmem : p ∈ {p ∈ m.primeFactors | p ^ k ∣ m} :=
      Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p (by omega)).trans hpk, hm⟩, hpk⟩
    rw [← h, h1] at hmem
    simp at hmem
  · intro hno
    have hempty : (absProdDef_4 k m).primeFactors = ∅ := by
      rw [h, Finset.filter_eq_empty_iff]
      exact fun p hp => hno p (Nat.prime_of_mem_primeFactors hp)
    rcases Nat.primeFactors_eq_empty.1 hempty with h0 | h1
    · exact absurd h0 (prime_prod_ne_zero_lem k m)
    · exact h1

theorem sum_mem_lem_100 (n : ℕ) : ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

end CoreArithmeticNs3792

open CoreArithmeticNs3792 ArithmeticFunction in
theorem core_arithmetic_ne_zero_lem_202 : CoreArithmeticNs3792 := by
  intro k n B hk hn hB
  have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  have hcast : ∀ d : ℕ, ((d : ℕ) : ℤ) ^ k ∣ n ↔ d ^ k ∣ n.natAbs := fun d => by
    rw [← Int.natCast_dvd]; push_cast; rfl
  have hsub : (absProdDef_4 k n.natAbs).divisors ⊆
      {d ∈ Finset.Icc 1 B | ((d : ℕ) : ℤ) ^ k ∣ n} := by
    intro d hd
    have h_le_hyp_12952 := Nat.dvd_of_mem_divisors hd
    have hdk : d ^ k ∣ n.natAbs := (pow_dvd_pow_of_dvd h_le_hyp_12952 k).trans (core_arithmetic_ne_zero_lem_232 k n.natAbs)
    have core_arithmetic_exists_lem_828 : 0 < d := Nat.pos_of_mem_divisors hd
    have hle : d ≤ n.natAbs :=
      (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdk)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨core_arithmetic_exists_lem_828, hle.trans hB⟩, (hcast d).2 hdk⟩
  have witt_subspace_eq_zero_lem_174 : ∀ d ∈ {d ∈ Finset.Icc 1 B | ((d : ℕ) : ℤ) ^ k ∣ n},
      d ∉ (absProdDef_4 k n.natAbs).divisors → moebius d = 0 := by
    intro d hd hnot
    by_contra hμ
    have hsq := moebius_ne_zero_iff_squarefree.1 hμ
    have hdk := (hcast d).1 (Finset.mem_filter.1 hd).2
    exact hnot (Nat.mem_divisors.2 ⟨core_arithmetic_dvd_lem_160 hk hm hsq hdk, prime_prod_ne_zero_lem k n.natAbs⟩)
  rw [← Finset.sum_subset hsub witt_subspace_eq_zero_lem_174, sum_mem_lem_100]
  have hiff : absProdDef_4 k n.natAbs = 1 ↔ IsPrimeNeZeroPred28 k n := by
    rw [prime_dvd_lem_4 hk hm]
    refine ⟨fun h => ⟨hn, fun p hp hpk => h p hp ((hcast p).1 (by exact_mod_cast hpk))⟩,
      fun h p hp hpk => h.2 p hp ?_⟩
    exact_mod_cast (hcast p).2 hpk
  by_cases h : IsPrimeNeZeroPred28 k n <;> simp [h, hiff]

end Arithmetic2.LinearRecurrenceNs154
