module

public import Mathlib

@[expose] public section

namespace AuxNs3019

private lemma aux_le_lem_3492 {n d : ℕ} (hn : 0 < n) (h : d ∣ n) (hd : d < n) :
    ∃ k, 2 ≤ k ∧ d * k = n ∧ 1 ≤ d ∧ 2 * d ≤ n := by
  obtain ⟨k, rfl⟩ := h
  have hk : 2 ≤ k := by
    by_contra hk
    interval_cases k <;> simp_all
  refine ⟨k, hk, rfl, ?_, by nlinarith⟩
  rcases Nat.eq_zero_or_pos d with rfl | aux_sym_6653
  · simp at hn
  · exact aux_sym_6653

private lemma aux_le_lem_9595 {n b c m : ℕ} (hb : b * 3 = n) (hc : c * m = n)
    (hm : 3 ≤ m) (h : 2 * b + 2 * c = n + 4) :
    (n = 12 ∨ n = 24 ∨ n = 60) ∧ n ≤ 5 * b ∧ n ≤ 5 * c := by
  have h_step_21979 : m ≤ 5 := by nlinarith
  interval_cases m <;> omega

private lemma aux_sym_986 {n b c l m : ℕ} (hb : b * l = n) (hc : c * m = n) (hl : 2 ≤ l)
    (hm : 2 ≤ m) (h : 2 * b + 2 * c = n + 4) :
    b = 2 ∨ c = 2 ∨ ((n = 12 ∨ n = 24 ∨ n = 60) ∧ n ≤ 5 * b ∧ n ≤ 5 * c) := by
  rcases Nat.eq_or_lt_of_le hl with rfl | h_step_27671
  · right; left; omega
  rcases Nat.eq_or_lt_of_le hm with rfl | aux_sym_1236
  · left; omega
  rcases Nat.eq_or_lt_of_le h_step_27671 with rfl | h_step_2231
  · exact Or.inr (Or.inr (aux_le_lem_9595 hb hc aux_sym_1236 h))
  rcases Nat.eq_or_lt_of_le aux_sym_1236 with rfl | h_step_12318
  · have := aux_le_lem_9595 hc hb h_step_27671 (by omega)
    exact Or.inr (Or.inr ⟨this.1, this.2.2, this.2.1⟩)
  exfalso
  nlinarith

theorem aux_sym_2580 {n : ℕ} {s : Multiset ℕ} (hn : 0 < n) (hs : ∀ d ∈ s, d ∣ n ∧ d < n)
    (hsum : (s.map (n - ·)).sum = 2 * (n - 1)) :
    n = 1 ∨ s = {1, 1} ∨ 2 ∈ s ∨ (n ∈ ({12, 24, 60} : Finset ℕ) ∧ ∀ d ∈ s, n ≤ 5 * d) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  have hs' : ∀ d ∈ l, ∃ k, 2 ≤ k ∧ d * k = n ∧ 1 ≤ d ∧ 2 * d ≤ n := fun d hd =>
    aux_le_lem_3492 hn (hs d hd).1 (hs d hd).2
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · left
    simp at hsum
    omega
  · obtain ⟨-, -, -, ha⟩ := hs' a (by simp)
    simp at hsum
    omega
  · obtain ⟨-, -, -, aux_sym_4153, ha⟩ := hs' a (by simp)
    obtain ⟨-, -, -, hb1, hb⟩ := hs' b (by simp)
    simp at hsum
    right; left
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    rfl
  · obtain ⟨k, hk, hak, -, ha⟩ := hs' a (by simp)
    obtain ⟨l, hl, hbl, -, hb⟩ := hs' b (by simp)
    obtain ⟨m, hm, aux_sym_7610, -, hc⟩ := hs' c (by simp)
    have habc : a + b + c = n + 2 := by
      simp at hsum
      omega
    right; right
    have key : a = 2 ∨ b = 2 ∨ c = 2 ∨
        ((n = 12 ∨ n = 24 ∨ n = 60) ∧ n ≤ 5 * a ∧ n ≤ 5 * b ∧ n ≤ 5 * c) := by
      have h2 : k = 2 ∨ l = 2 ∨ m = 2 := by
        by_contra h2
        push Not at h2
        have : 3 * a ≤ n := by nlinarith [Nat.lt_of_le_of_ne hk (Ne.symm h2.1)]
        have : 3 * b ≤ n := by nlinarith [Nat.lt_of_le_of_ne hl (Ne.symm h2.2.1)]
        have : 3 * c ≤ n := by nlinarith [Nat.lt_of_le_of_ne hm (Ne.symm h2.2.2)]
        omega
      rcases h2 with rfl | rfl | rfl
      · rcases aux_sym_986 hbl aux_sym_7610 hl hm (by omega) with h | h | h <;> omega
      · rcases aux_sym_986 hak aux_sym_7610 hk hm (by omega) with h | h | h <;> omega
      · rcases aux_sym_986 hak hbl hk hl (by omega) with h | h | h <;> omega
    simp
    omega
  · obtain ⟨-, -, -, -, ha⟩ := hs' a (by simp)
    obtain ⟨-, -, -, -, hb⟩ := hs' b (by simp)
    obtain ⟨-, -, -, -, hc⟩ := hs' c (by simp)
    obtain ⟨-, -, -, -, hd⟩ := hs' d (by simp)
    simp at hsum
    omega

end AuxNs3019
