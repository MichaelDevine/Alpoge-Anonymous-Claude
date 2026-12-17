module
public import Proofs.Measure.MeasurableEqZero
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs5789.AuxNs1675

theorem aux_eq_lem_1494 {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) (i : ℕ) :
    aux_sym_153 1 0 om i = (aux_sym_8356 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ aux_sym_8356 1 om i := by
    cases i with
    | zero => rw [aux_eq_lem_3682]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [aux_eq_lem_4984]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [aux_sym_153, auxDef_4841, auxDef_2225, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

def auxDef_1169 (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => aux_sym_338 1 0 N k - aux_sym_338 1 0 N (k + 1)

theorem aux_le_lem_4068 (N k : ℕ) : 0 ≤ auxDef_1169 N k := by
  cases k with
  | zero => simp [auxDef_1169]
  | succ k => exact sub_nonneg.2 (aux_lem_11652 le_rfl N (Nat.le_succ k))

theorem aux_eq_lem_1309 (N k : ℕ) :
    auxDef_1169 (N + 1) (k + 1) = (auxDef_1169 N k + 2 * auxDef_1169 N (k + 1) + auxDef_1169 N (k + 1 + 1)) / 4 := by
  have hn := aux_le_lem_5804 1 0 N
  simp only [auxDef_1169, aux_eq_lem_479]
  rw [aux_eq_lem_1494 hn, aux_eq_lem_1494 hn, aux_eq_lem_4984]
  cases k with
  | zero => simp only [auxDef_1169, aux_eq_lem_3682]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [auxDef_1169, aux_eq_lem_4984]; ring

def auxDef_8907 (L : ℕ) : ℝ := 1 - 2 / ((L : ℝ) + 2) ^ 2

def auxDef_2879 (L k : ℕ) : ℝ := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

def auxDef_13240 (L N k : ℕ) : ℝ := 1 - (k : ℝ) / L - auxDef_8907 L ^ N * auxDef_2879 L k / ((L : ℝ) + 1)

theorem aux_le_lem_7469 (L : ℕ) : 0 ≤ auxDef_8907 L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [auxDef_8907, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem aux_le_lem_3721 {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ auxDef_2879 L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem aux_le_lem_7840 (L k : ℕ) : 4 * auxDef_2879 L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [auxDef_2879]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem aux_eq_lem_13870 (L k : ℕ) : auxDef_2879 L k + 2 * auxDef_2879 L (k + 1) + auxDef_2879 L (k + 1 + 1) = 4 * auxDef_2879 L (k + 1) - 2 := by
  simp only [auxDef_2879]; push_cast; ring

theorem aux_le_lem_5298 (L N k : ℕ) : auxDef_8907 L ^ N * (auxDef_2879 L (k + 1) - 1 / 2) ≤ auxDef_8907 L ^ (N + 1) * auxDef_2879 L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * auxDef_2879 L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [aux_le_lem_7840 L (k + 1)]
  have hr : auxDef_8907 L * auxDef_2879 L (k + 1) = auxDef_2879 L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * auxDef_2879 L (k + 1) := by
    unfold auxDef_8907; ring
  have hp := pow_nonneg (aux_le_lem_7469 L) N
  calc auxDef_8907 L ^ N * (auxDef_2879 L (k + 1) - 1 / 2) ≤ auxDef_8907 L ^ N * (auxDef_8907 L * auxDef_2879 L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = auxDef_8907 L ^ (N + 1) * auxDef_2879 L (k + 1) := by rw [pow_succ]; ring

theorem aux_le_lem_9340 (L : ℕ) (hL : 1 ≤ L) (N k : ℕ) (hk : k ≤ L + 1) : auxDef_13240 L N k ≤ auxDef_1169 N k := by
  have h_step_14704 : (0 : ℝ) < L := by exact_mod_cast hL
  have aux_sym_9303 : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (aux_le_lem_3721 hk) aux_sym_9303.le
      simp only [auxDef_13240, auxDef_1169, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ auxDef_2879 L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ aux_sym_9303, one_sub_div h_step_14704.ne', div_mul_eq_mul_div, div_le_iff₀ h_step_14704]
        simp only [auxDef_2879]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) h_step_14704.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : auxDef_1169 0 (k + 1) = 0 := by simp [auxDef_1169, aux_sym_7464]
      rw [hg]
      simp only [auxDef_13240, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (aux_le_lem_7469 L) (N + 1)) (aux_le_lem_3721 (Nat.zero_le (L + 1))))
        aux_sym_9303.le
      simp only [auxDef_13240, auxDef_1169, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with h_step_22207 | h_step_22207
      · have i0 := ih k (by omega)
        have aux_sym_7635 := ih (k + 1) (by omega)
        have aux_sym_4725 := ih (k + 1 + 1) (by omega)
        have avg : (auxDef_13240 L N k + 2 * auxDef_13240 L N (k + 1) + auxDef_13240 L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - auxDef_8907 L ^ N * (auxDef_2879 L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := aux_eq_lem_13870 L k
          simp only [auxDef_13240]
          push_cast
          linear_combination (-(auxDef_8907 L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (aux_le_lem_5298 L N k) aux_sym_9303.le
        rw [aux_eq_lem_1309]
        simp only [auxDef_13240]
        linarith
      · have h_step_8113 : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) h_step_22207
        have hw : auxDef_2879 L (k + 1) = 0 := by simp only [auxDef_2879]; push_cast; rw [h_step_8113]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ h_step_14704]; push_cast; linarith
        have := aux_le_lem_4068 (N + 1) (k        + 1)
        simp only [auxDef_13240, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem aux_le_lem_8050 (L : ℕ) : auxDef_8907 L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : auxDef_8907 L = 1 - x := rfl
  have h_step_21100 : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have aux_sym_7333 : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have h_step_32777 : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have aux_sym_8200 : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [h_step_21100]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left h_step_32777 (pow_nonneg (by linarith) _)
    _ ≤ 1 := aux_sym_8200

theorem aux_le_lem_2236 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ aux_sym_338 1 0 ((4 * j + 2) ^ 3) i - aux_sym_338 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := aux_le_lem_9340 (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : auxDef_1169 ((4 * j + 2) ^ 3) (i + 1) = aux_sym_338 1 0 ((4 * j + 2) ^ 3) i - aux_sym_338 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [auxDef_13240]
  have hb := aux_le_lem_8050 (4 * j)
  have hp := pow_nonneg (aux_le_lem_7469 (4 * j)) ((4 * j + 2) ^ 3)
  have hw := aux_le_lem_7840 (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := auxDef_8907 (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := auxDef_2879 (4 * j) (i + 1) with h_step_21501
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end aux_sym_9833.AuxNs5789.AuxNs1675
