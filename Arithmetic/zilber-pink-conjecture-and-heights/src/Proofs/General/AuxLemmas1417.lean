module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open Classical in
def auxDef_14273 (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

def aux_sym_3226 (P : ℕ) (x : ℝ) : ℕ := P ^ auxDef_14273 P x

def auxDef_3200 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := aux_sym_3226 P x ^ (n + 3)

def auxDef_6767 (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := auxDef_3200 P x n * (q / (auxDef_3200 P x n * aux_sym_3226 P x ^ j))

def auxDef_10094 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := auxDef_3200 P x n * aux_sym_3226 P x

theorem aux_le_lem_10037 {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ aux_sym_3226 P x ∧ (aux_sym_3226 P x : ℝ) < P * x ∧ P ∣ aux_sym_3226 P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ auxDef_14273 P x ∧ 0 < auxDef_14273 P x ∧
      (P : ℝ) ^ (auxDef_14273 P x - 1) < x := by
    unfold auxDef_14273
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold aux_sym_3226
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ auxDef_14273 P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem aux_lt_lem_683 (P : ℕ) (x : ℝ) : 0 < aux_sym_3226 P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : auxDef_14273 0 x = 0 := by
      unfold auxDef_14273
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [aux_sym_3226, h0]
  · unfold aux_sym_3226
    exact pow_pos hP _

theorem aux_lem_14821 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    auxDef_3200 P x n ∣ auxDef_6767 P x n q j ∧ auxDef_3200 P x n ∣ auxDef_10094 P x n ∧ aux_sym_3226 P x ∣ auxDef_3200 P x n := by
  unfold auxDef_6767 auxDef_10094 auxDef_3200
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

theorem aux_le_lem_581 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    auxDef_6767 P x n q j * aux_sym_3226 P x ^ j ≤ q ∧
      (q : ℝ) - auxDef_3200 P x n * aux_sym_3226 P x ^ j ≤ auxDef_6767 P x n q j * aux_sym_3226 P x ^ j := by
  have hΓ := aux_lt_lem_683 P x
  have hs : 0 < auxDef_3200 P x n := by unfold auxDef_3200; exact pow_pos hΓ _
  have hsG : 0 < auxDef_3200 P x n * aux_sym_3226 P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : auxDef_6767 P x n q j * aux_sym_3226 P x ^ j
      = q / (auxDef_3200 P x n * aux_sym_3226 P x ^ j) * (auxDef_3200 P x n * aux_sym_3226 P x ^ j) := by
    unfold auxDef_6767; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < auxDef_6767 P x n q j * aux_sym_3226 P x ^ j + auxDef_3200 P x n * aux_sym_3226 P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (auxDef_6767 P x n q j : ℝ) * (aux_sym_3226 P x : ℝ) ^ j
      + (auxDef_3200 P x n : ℝ) * (aux_sym_3226 P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem aux_le_lem_1118 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    auxDef_6767 P x n q (j + 1) * aux_sym_3226 P x ≤ auxDef_6767 P x n q j := by
  unfold auxDef_6767
  rw [pow_succ, ← mul_assoc (auxDef_3200 P x n),
    ← Nat.div_div_eq_div_mul q (auxDef_3200 P x n * aux_sym_3226 P x ^ j) (aux_sym_3226 P x),
    mul_assoc (auxDef_3200 P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem aux_le_lem_3153 {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : auxDef_3200 P x n * aux_sym_3226 P x ^ j ≤ q) : auxDef_3200 P x n ≤ auxDef_6767 P x n q j ∧ 0 < auxDef_6767 P x n q j := by
  have hΓ := aux_lt_lem_683 P x
  have hs : 0 < auxDef_3200 P x n := by unfold auxDef_3200; exact pow_pos hΓ _
  have hsG : 0 < auxDef_3200 P x n * aux_sym_3226 P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (auxDef_3200 P x n * aux_sym_3226 P x ^ j) := Nat.div_pos hq hsG
  unfold auxDef_6767
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869
