module
public import Mathlib

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open Classical in
def IsCoreArithmeticExistsPred530 (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

def coreArithmeticDef_870 (P : ℕ) (x : ℝ) : ℕ := P ^ IsCoreArithmeticExistsPred530 P x

def coreArithmeticDef_696 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := coreArithmeticDef_870 P x ^ (n + 3)

def coreArithmeticDef_1414 (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := coreArithmeticDef_696 P x n * (q / (coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j))

def IsCoreArithmeticLePred362 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x

theorem core_arithmetic_le_lem_6390 {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ coreArithmeticDef_870 P x ∧ (coreArithmeticDef_870 P x : ℝ) < P * x ∧ P ∣ coreArithmeticDef_870 P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ IsCoreArithmeticExistsPred530 P x ∧ 0 < IsCoreArithmeticExistsPred530 P x ∧
      (P : ℝ) ^ (IsCoreArithmeticExistsPred530 P x - 1) < x := by
    unfold IsCoreArithmeticExistsPred530
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold coreArithmeticDef_870
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ IsCoreArithmeticExistsPred530 P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem abs_eq_zero_lem_242 (P : ℕ) (x : ℝ) : 0 < coreArithmeticDef_870 P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : IsCoreArithmeticExistsPred530 0 x = 0 := by
      unfold IsCoreArithmeticExistsPred530
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [coreArithmeticDef_870, h0]
  · unfold coreArithmeticDef_870
    exact pow_pos hP _

theorem core_arithmetic_dvd_lem_68 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    coreArithmeticDef_696 P x n ∣ coreArithmeticDef_1414 P x n q j ∧ coreArithmeticDef_696 P x n ∣ IsCoreArithmeticLePred362 P x n ∧ coreArithmeticDef_870 P x ∣ coreArithmeticDef_696 P x n := by
  unfold coreArithmeticDef_1414 IsCoreArithmeticLePred362 coreArithmeticDef_696
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

theorem core_arithmetic_le_lem_444 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    coreArithmeticDef_1414 P x n q j * coreArithmeticDef_870 P x ^ j ≤ q ∧
      (q : ℝ) - coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j ≤ coreArithmeticDef_1414 P x n q j * coreArithmeticDef_870 P x ^ j := by
  have hΓ := abs_eq_zero_lem_242 P x
  have hs : 0 < coreArithmeticDef_696 P x n := by unfold coreArithmeticDef_696; exact pow_pos hΓ _
  have hsG : 0 < coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : coreArithmeticDef_1414 P x n q j * coreArithmeticDef_870 P x ^ j
      = q / (coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j) * (coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j) := by
    unfold coreArithmeticDef_1414; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < coreArithmeticDef_1414 P x n q j * coreArithmeticDef_870 P x ^ j + coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (coreArithmeticDef_1414 P x n q j : ℝ) * (coreArithmeticDef_870 P x : ℝ) ^ j
      + (coreArithmeticDef_696 P x n : ℝ) * (coreArithmeticDef_870 P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem core_arithmetic_le_lem_798 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    coreArithmeticDef_1414 P x n q (j + 1) * coreArithmeticDef_870 P x ≤ coreArithmeticDef_1414 P x n q j := by
  unfold coreArithmeticDef_1414
  rw [pow_succ, ← mul_assoc (coreArithmeticDef_696 P x n),
    ← Nat.div_div_eq_div_mul q (coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j) (coreArithmeticDef_870 P x),
    mul_assoc (coreArithmeticDef_696 P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem core_arithmetic_le_lem_2094 {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j ≤ q) : coreArithmeticDef_696 P x n ≤ coreArithmeticDef_1414 P x n q j ∧ 0 < coreArithmeticDef_1414 P x n q j := by
  have hΓ := abs_eq_zero_lem_242 P x
  have hs : 0 < coreArithmeticDef_696 P x n := by unfold coreArithmeticDef_696; exact pow_pos hΓ _
  have hsG : 0 < coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ j) := Nat.div_pos hq hsG
  unfold coreArithmeticDef_1414
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
