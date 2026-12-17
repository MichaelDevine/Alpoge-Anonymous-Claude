module

public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

private lemma aux_le_lem_5778 (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ auxDef_6334 d H b :=
  Nat.le_add_left _ _

private lemma aux_le_lem_6462 (d H b : ℕ) :
    auxDef_3375 d H + d ≤ auxDef_6334 d H b := by
  unfold auxDef_6334
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma aux_le_lem_374 (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : auxDef_7861 K d H k a b ≤ N) (h_step_10567 : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * auxDef_6334 d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * auxDef_6334 d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) h_step_10567
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem aux_lem_6715 : auxDef_2596 := by
  intro h_step_14236 h_step_42044 h_step_36126 K hK f hf H hH k hk a b N L hN h_step_10567 h_step_48183
  have h_step_45611 := aux_le_lem_6462 f.natDegree H b
  have h_step_52808 := aux_le_lem_5778 f.natDegree H b
  have hper := aux_le_lem_374 K hN h_step_10567
  obtain ⟨h_step_1958, h_step_31506⟩ := h_step_14236 f hf H hH k hk (auxDef_6334 f.natDegree H b) h_step_45611
  have h_step_43054 := h_step_36126 K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) h_step_10567 h_step_48183
  have hE := abs_le.1 (h_step_42044 f k (auxDef_6334 f.natDegree H b) N L)
  set z := auxDef_6334 f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (polyEvalDef_5 f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := polyPrimeIInfDef f k with hc
  have h_step_26352 : (polyEvalDef_12 f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold polyEvalDef_12
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have h_step_5078 : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (polyEvalDef_12 f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | primeDef_10 k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold polyEvalDef_12
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨h_step_24723, h_step_43070⟩ := hm
    by_cases hpf : primeDef_10 k (f.eval m)
    · exact Or.inl ⟨h_step_24723, hpf⟩
    · refine Or.inr ⟨h_step_24723, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra aux_sym_8036
          push Not at aux_sym_8036
          exact hpf ⟨h0, aux_sym_8036⟩
        obtain ⟨p, hp, h_step_37899⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) h_step_37899⟩
        by_contra hpz
        push Not at hpz
        exact h_step_43070 p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ h_step_37899
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h_step_14704 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h_step_13415 : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h_step_16633 : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast h_step_52808
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) h_step_16633
  have h_step_24935 : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have h_step_42771 : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right h_step_31506 h_step_14704
  have h_step_24947 : 0 ≤ (P - c) * L := mul_nonneg h_step_1958 h_step_14704
  have aux_sym_7858 : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have h_step_24274 : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [aux_sym_7858] at h4 h_step_43054
  rw [h_step_24274] at h_step_24935
  rw [abs_le]
  constructor <;> linarith

end AuxNs3019.AuxNs5030
