module

public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

private lemma core_arithmetic_le_lem_3796 (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ coreArithmeticDef_1334 d H b :=
  Nat.le_add_left _ _

private lemma core_arithmetic_le_lem_4192 (d H b : ℕ) :
    coreArithmeticDef_728 d H + d ≤ coreArithmeticDef_1334 d H b := by
  unfold coreArithmeticDef_1334
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma core_arithmetic_le_lem_290 (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : coreArithmeticDef_1662 K d H k a b ≤ N) (h_ne_zero_hyp_354 : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * coreArithmeticDef_1334 d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * coreArithmeticDef_1334 d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) h_ne_zero_hyp_354
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem core_arithmetic_eq_lem_5160 : IsLinearRecurrenceEqPred40 := by
  intro h_step_hyp_16146 h_step_hyp_47554 h_ideal_hyp_96 K hK f hf H hH k hk a b N L hN h_ne_zero_hyp_354 h_step_hyp_54414
  have h_eq_hyp_7932 := core_arithmetic_le_lem_4192 f.natDegree H b
  have h_nat_deg_eq_hyp_38 := core_arithmetic_le_lem_3796 f.natDegree H b
  have hper := core_arithmetic_le_lem_290 K hN h_ne_zero_hyp_354
  obtain ⟨h_step_hyp_2284, h_step_hyp_35722⟩ := h_step_hyp_16146 f hf H hH k hk (coreArithmeticDef_1334 f.natDegree H b) h_eq_hyp_7932
  have h_mem_hyp_3310 := h_ideal_hyp_96 K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) h_ne_zero_hyp_354 h_step_hyp_54414
  have hE := abs_le.1 (h_step_hyp_47554 f k (coreArithmeticDef_1334 f.natDegree H b) N L)
  set z := coreArithmeticDef_1334 f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := primeProdDef_2 f k with hc
  have h_subset_hyp_140 : (absDef_158 f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold absDef_158
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have h_mem_hyp_440 : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (absDef_158 f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | IsMvpolyPolyPrimeNeZeroPred k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold absDef_158
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨h_ne_zero_hyp_884, h_le_hyp_11988⟩ := hm
    by_cases hpf : IsMvpolyPolyPrimeNeZeroPred k (f.eval m)
    · exact Or.inl ⟨h_ne_zero_hyp_884, hpf⟩
    · refine Or.inr ⟨h_ne_zero_hyp_884, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra coeff_ne_zero_of_val_lem
          push Not at coeff_ne_zero_of_val_lem
          exact hpf ⟨h0, coeff_ne_zero_of_val_lem⟩
        obtain ⟨p, hp, h_step_hyp_42908⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) h_step_hyp_42908⟩
        by_contra hpz
        push Not at hpz
        exact h_le_hyp_11988 p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ h_step_hyp_42908
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h_le_hyp_4022 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h_step_hyp_15188 : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h_step_hyp_18826 : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast h_nat_deg_eq_hyp_38
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) h_step_hyp_18826
  have h_norm_lt_hyp_44 : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have h_le_hyp_11912 : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right h_step_hyp_35722 h_le_hyp_4022
  have h_le_hyp_6950 : 0 ≤ (P - c) * L := mul_nonneg h_step_hyp_2284 h_le_hyp_4022
  have matrix_linear_eq_lem_9940 : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have h_eq_hyp_4282 : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [matrix_linear_eq_lem_9940] at h4 h_mem_hyp_3310
  rw [h_eq_hyp_4282] at h_norm_lt_hyp_44
  rw [abs_le]
  constructor <;> linarith

end Corollaries.ArtinGaloisNs2296
