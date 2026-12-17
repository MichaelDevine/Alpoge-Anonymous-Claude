import Foundations.MvPolynomial.MvpolyPolyEnnrealLe2

section

noncomputable section
namespace aux_sym_4781.EnnrealNnrealNs
open scoped ENNReal
open aux_sym_6310 aux_sym_6310.AuxNs20

def ennrealNnrealSumDef_3 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, aux_sym_6310.aux_sym_127 (m := m) x (aux_sym_6310.aux_sym_6277 p) (fun a => aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6729 p i)
        a < l * T)
      + ∑ i : Fin n, aux_sym_6310.aux_sym_127 (m := m) x (aux_sym_6310.aux_sym_6277 p) (fun a => (l + c) * T < aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6729 p
          i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, aux_sym_6310.aux_sym_127 (m := m) x (aux_sym_6310.aux_sym_3039 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_10634 p
              i0) a))
    < aux_sym_6310.aux_sym_127 (n := n) (m := m) x (aux_sym_6310.aux_sym_6277 p) (fun _ => True)

theorem aux_lem_24198 (n q b c' l : ℕ) (hb : 8 * q * n ≤ 2 ^ b)
    (hc' : 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c') :
    ennrealNnrealSumDef_3 n q (b + 1 + 2 * c') (4 ^ ((l + b + 1) / 2) - 1) l := by
  unfold ennrealNnrealSumDef_3
  intro p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h_step_6129 : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with h_step_4499
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [h_step_4499, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have h_step_18726 : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have aux_sym_10234 : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 h_step_18726.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) aux_sym_10234 two_ne_zero
  have h_step_14262 : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, h_step_14620⟩ := aux_ne_zero_lem_1076 (n := n) (m := m) hp hx1
  set F := aux_sym_127 (n := n) (m := m) (z ^ 2) (aux_sym_6277 p) (fun _ => True) with h_step_29193
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
      (fun a => a.wt (aux_sym_6729 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := ennreal_nnreal_le_lem_14 (l := l) hp h_step_14262 hT i
    apply aux_lem_114 l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h_step_6129]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p) (fun a => a.wt (aux_sym_6729 p i) < l * T))
        = 2 ^ (l + b) * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p) (fun a => a.wt (aux_sym_6729 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => a.wt (aux_sym_6729 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i)) ≤ 2 * F := by
    intro i
    have hu := aux_lem_12908 (u := h + c') hp hz h4.le i
    apply aux_lem_114 h
    have hmono := aux_sym_6856 (m := m) (z ^ 2) (aux_sym_6277 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (aux_sym_6729 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i)))
        = 2 ^ (h + c') * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => 2 * (h + c') * T < a.wt (aux_sym_6729 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h_step_6129, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have aux_sym_9222 : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * aux_sym_127 (m := m) (z ^ 2) (aux_sym_3039 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := ennreal_nnreal_le_lem_16 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := aux_sym_6856 (m := m) (z ^ 2) (aux_sym_3039 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (aux_sym_10634 p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (aux_sym_10634 p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := aux_sym_127 (m := m) (z ^ 2) (aux_sym_3039 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (aux_sym_10634 p i0)) with hS
    have aux_sym_2947 : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply aux_lem_114 (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * aux_sym_127 (m := m) (z ^ 2) (aux_sym_3039 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (aux_sym_10634 p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
      (fun a => a.wt (aux_sym_6729 p i) < l * T)) ≤ F := by
    apply aux_lem_114 b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => a.wt (aux_sym_6729 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => a.wt (aux_sym_6729 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i))) ≤ F := by
    apply aux_lem_114 c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have aux_sym_7098 : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_3039 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0))) ≤ F := by
    apply aux_lem_114 c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, aux_sym_127 (m := m) (z ^ 2)
          (aux_sym_3039 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * aux_sym_127 (m := m) (z ^ 2)
          (aux_sym_3039 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => aux_sym_9222 e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [ennreal_nnreal_eq_lem_5]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) aux_sym_7098
  have aux_sym_4030 : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 h_step_14620 (by norm_num)
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => a.wt (aux_sym_6729 p i) < l * T)
        + ∑ i : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_6277 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (aux_sym_6729 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, aux_sym_127 (m := m) (z ^ 2) (aux_sym_3039 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd aux_sym_4030 (not_lt.2 this)

end aux_sym_4781.EnnrealNnrealNs
