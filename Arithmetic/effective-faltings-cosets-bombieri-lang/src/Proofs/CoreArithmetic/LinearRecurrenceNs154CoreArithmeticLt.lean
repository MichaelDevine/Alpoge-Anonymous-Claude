module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154

namespace CoreArithmeticNs620

open Polynomial ArithmeticFunction

open scoped Classical in
theorem core_arithmetic_lt_lem_50 (c : ℤ) (k X : ℕ) : cardAbsDef_2 (C c) k X = if IsPrimeNeZeroPred28 k c then X else 0 := by
  unfold cardAbsDef_2
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem core_arithmetic_ne_zero_lem_366 (c : ℤ) (n : ℕ) : abelianHeightsDef_528 (C c) n = if (n : ℤ) ∣ c then n else 0 := by
  unfold abelianHeightsDef_528
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem core_arithmetic_mem_lem_710 (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (moebius d : ℝ) * abelianHeightsDef_528 (C c) (d ^ k) / (d : ℝ) ^ k =
      if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0 := by
  rw [core_arithmetic_ne_zero_lem_366]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  by_cases log_height_le_lem_26 : ((d : ℕ) : ℤ) ^ k ∣ c
  · have hle : d ≤ c.natAbs := by
      have h1 : d ^ k ∣ c.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr log_height_le_lem_26
        simpa [Int.natAbs_pow] using this
      exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1)
    have hmem : d ∈ Finset.Icc 1 c.natAbs := Finset.mem_Icc.mpr ⟨hd, hle⟩
    have hcast : (((d ^ k : ℕ) : ℤ)) ∣ c := by exact_mod_cast log_height_le_lem_26
    simp only [hcast, hmem, log_height_le_lem_26, and_self, ↓reduceIte]
    push_cast
    field_simp
  · simp [log_height_le_lem_26]

open scoped Classical in
theorem core_arithmetic_eq_lem_7262 (hM : CoreArithmeticNs3792) (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    sumDef_456 (C c) k = if IsPrimeNeZeroPred28 k c then 1 else 0 := by
  classical
  unfold sumDef_456
  simp_rw [core_arithmetic_mem_lem_710 c hc k hk]
  rw [tsum_eq_sum (s := Finset.Icc 1 c.natAbs) (fun d hd => by simp [hd])]
  have key := hM k c c.natAbs hk hc le_rfl
  rw [Finset.sum_filter] at key
  have hsum : ∑ d ∈ Finset.Icc 1 c.natAbs,
      (if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0) =
      ((∑ d ∈ Finset.Icc 1 c.natAbs, if ((d : ℕ) : ℤ) ^ k ∣ c then moebius d else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [hd, true_and]
  rw [hsum, key]
  split_ifs <;> simp

end CoreArithmeticNs620

open Polynomial CoreArithmeticNs620 in
theorem coeff_eq_lem_220 (hM : CoreArithmeticNs3792) : CoreArithmeticNs620 := by
  intro f hsep IsPolyCoeffNatDegLePred6 k hk X
  have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero IsPolyCoeffNatDegLePred6
  set c := f.coeff 0
  have hc : c ≠ 0 := by
    intro h0
    rw [hf, h0, map_zero, Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  rw [hf, core_arithmetic_lt_lem_50, core_arithmetic_eq_lem_7262 hM c hc k (by omega)]
  split_ifs <;> simp

end Arithmetic2.LinearRecurrenceNs154
