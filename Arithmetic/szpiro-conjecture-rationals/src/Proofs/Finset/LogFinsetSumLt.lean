import Proofs.MvPolynomial.MvpolySubmodulePrime11
import Proofs.General.AuxEqZeroLemmas

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514

theorem aux_lem_14249 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem aux_le_lem_8191 : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := aux_le_lem_8191 (k + 3)
    rw [pow_succ]
    nlinarith

theorem aux_lt_lem_602 (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have aux_sym_5848 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h_step_3248 := aux_le_lem_8191 k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_step_26305 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (aux_lem_14249 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with h_step_47949
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h_step_26305) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h_step_26305 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith

theorem aux_eq_lem_6606 (k s : ℕ) (hk : 1 ≤ k) :
    auxDef_12410 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have aux_sym_6142 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : aux_sym_2158 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold aux_sym_2158; field_simp
  unfold auxDef_12410 aux_sym_6769 aux_sym_5202
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold aux_sym_2158
  push_cast
  field_simp
  ring

theorem aux_le_lem_7661 (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (aux_lem_14249 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have h_step_38535 : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) h_step_38535
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

theorem aux_le_lem_2225 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem aux_eq_lem_9054 (k s : ℕ) (hk : 1 ≤ k) :
    aux_sym_3479 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold aux_sym_3479
  rw [aux_eq_lem_6606 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem aux_le_lem_2063 (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    aux_sym_9892 d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : aux_sym_9892 d n k s ≤ auxDef_10321 (k * k) (aux_sym_3479 k s) :=
    aux_sym_3181.1 (n * d) (k * k) (aux_sym_3479 k s) (aux_sym_3479 k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := aux_sym_3181.2 (k * k) (aux_sym_3479 k s)
  have hX := aux_le_lem_7661 k s hs
  have hw := (aux_lem_14249 k).le
  have h3 : 8 * aux_sym_3479 k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [aux_eq_lem_9054 k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have h_step_32508 : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc aux_sym_9892 d n k s ≤ (8 * aux_sym_3479 k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]

theorem aux_lt_lem_353 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : finsetSumDef_30 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have hq : 0 < aux_sym_5202 k := by unfold aux_sym_5202; positivity
  have aux_sym_8919 : aux_sym_2158 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold aux_sym_2158; field_simp
  have hr0 : 0 ≤ aux_sym_2158 k / (k : ℝ) ^ 2 := by rw [aux_sym_8919]; positivity
  have h_step_54209 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : aux_sym_2158 k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [aux_sym_8919, div_le_one (by positivity)]; linarith
  have h_step_20869 : (k : ℝ) * (aux_sym_2158 k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [aux_sym_8919, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_step_12338 : ∀ i ∈ Finset.Ioc 0 s,
      aux_sym_6769 k s i ≤ 1 / (4 * aux_sym_5202 k) * (aux_sym_2158 k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold aux_sym_6769
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, aux_sym_6769 k s i ≤ 1 / (4 * aux_sym_5202 k) * (k * (aux_sym_2158 k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum h_step_12338).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have h_step_7003 : auxDef_12410 k s ≤ 1 / 2 := by
    rw [aux_eq_lem_6606 k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast aux_le_lem_2225 k s hk
  have hqs : aux_sym_5202 k * ∑ i ∈ Finset.Ioc 0 s, aux_sym_6769 k s i ≤ (k * (aux_sym_2158 k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ aux_sym_5202 k * (1 / (4 * aux_sym_5202 k) * (k * (aux_sym_2158 k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold finsetSumDef_30
  linarith

theorem aux_le_lem_6879 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    aux_sym_8628 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have aux_sym_6142 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * aux_sym_2158 k) = 4 * (k : ℝ) ^ 4 := by unfold aux_sym_2158; field_simp; ring
  have hc : aux_sym_6769 k s 1 * aux_sym_2158 k = 20 * (k : ℝ) ^ 2 * auxDef_12410 k s := by unfold auxDef_12410; field_simp
  have h_step_24650 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := aux_le_lem_2225 k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold aux_sym_8628
  rw [he, hc, aux_eq_lem_6606 k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (aux_le_lem_7661 k s hs)
    have hw := (aux_lem_14249 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN

theorem aux_lt_lem_781 (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have h_step_33581 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (aux_lem_14249 k) 6
  have aux_sym_619 := Nat.zero_le (k ^ 2)
  have aux_sym_2634 := Nat.zero_le (k ^ 3)
  have aux_sym_6603 := Nat.zero_le (k ^ 4)
  have h_step_14060 := Nat.zero_le (k ^ 5)
  have h_step_36088 := Nat.zero_le (k ^ 6)
  have := aux_lt_lem_602 k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this

theorem aux_lt_lem_297 (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have h_step_33581 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (aux_lem_14249 k) 6
  have aux_sym_619 := Nat.zero_le (k ^ 2)
  have aux_sym_2634 := Nat.zero_le (k ^ 3)
  have aux_sym_6603 := Nat.zero_le (k ^ 4)
  have h_step_14060 := Nat.zero_le (k ^ 5)
  have h_step_36088 := Nat.zero_le (k ^ 6)
  have := aux_lt_lem_602 k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this

theorem aux_lt_lem_1117 (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have h_step_26305 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (aux_lem_14249 k) 3
  have aux_sym_619 := Nat.zero_le (k ^ 2)
  have aux_sym_2634 := Nat.zero_le (k ^ 3)
  have := aux_lt_lem_602 k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this

theorem aux_lt_lem_1203 (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := aux_lem_14249 k
  have h_step_17156 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := aux_lt_lem_602 k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [h_step_17156]; omega)
  simpa using this

theorem aux_eq_lem_5515 (k : ℕ) : (aux_sym_5464 k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [aux_sym_5464]

theorem aux_lt_lem_596 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    aux_sym_8628 k s s / aux_sym_5464 k < (auxDef_12410 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := aux_le_lem_7661 k s hs
  have h_step_7003 := aux_eq_lem_6606 k s hk
  have E2 := aux_lt_lem_297 k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ auxDef_12410 k s / 2 := by
    rw [h_step_7003, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [aux_eq_lem_5515]; positivity)]
  calc aux_sym_8628 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := aux_le_lem_6879 k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (auxDef_12410 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (aux_sym_5464 k : ℝ) := by
        rw [aux_eq_lem_5515]; gcongr

theorem aux_le_lem_727 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ auxDef_12410 k s * aux_sym_5464 k := by
  have hXD := aux_le_lem_7661 k s hs
  have hX2 := aux_le_lem_2225 k s hk
  have aux_sym_10280 := aux_lt_lem_781 k hk
  have h_step_24650 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [aux_eq_lem_6606 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_step_24650]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ aux_sym_5464 k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) aux_sym_10280.le
  exact_mod_cast hN

theorem aux_le_lem_4453 (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩

theorem aux_le_lem_1470 (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (aux_lem_14249 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring

theorem aux_le_lem_4493 (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (h_step_9279 : 3 * k + 4 ≤ e)
    (aux_sym_5187 : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < aux_sym_5464 k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ aux_sym_5464 k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ aux_sym_5464 k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ aux_sym_5464 k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have h_step_47537 : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have h_step_17607 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (aux_le_lem_1470 k).trans (Nat.pow_le_pow_right (by norm_num) h_step_9279)
  have aux_sym_6640 : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (aux_le_lem_4453 k hk).2.2.1
    omega
  have aux_sym_969 : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := aux_lem_14249 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) aux_sym_5187
  have h_step_14371 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) h_step_47537
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul aux_sym_6640 (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) aux_sym_6640)) (by omega)
    have aux_sym_8407 : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ h_step_17607
    have aux_sym_6691 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := h_step_14371
      _ ≤ aux_sym_5464 k := hHL
  · have aux_sym_3389 : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have aux_sym_8407 : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left aux_sym_3389 k
        _ = H ^ (2 * k) := by ring
    have aux_sym_6691 : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have aux_sym_5404 : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul aux_sym_969 aux_sym_5404
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ aux_sym_5464 k := hHL

theorem log_le_lem_208 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    aux_sym_9892 d n k s < aux_sym_5464 k ∧
    (k + 1 : ℝ) * Real.log ((aux_sym_9892 d n k s + 2) * (k + 1)) + 2 ≤ aux_sym_2158 k / k * aux_sym_5464 k ∧
    (k + 2) ^ (2 * k + 2) * ((aux_sym_9892 d n k s + 2) ^ k + 8) ≤ aux_sym_5464 k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := aux_le_lem_4453 k hk
  have h_step_48520 : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := aux_lt_lem_1117 k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := aux_le_lem_4493 k (aux_sym_9892 d n k s) _ hk (aux_le_lem_2063 d n k s hk hs hd hn)
    (hp.1.trans h_step_48520) (hp.2.1.trans h_step_48520) hE
  refine ⟨h1, ?_, h3⟩
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((aux_sym_9892 d n k s : ℝ) + 2) * (k + 1) := by positivity
  have aux_sym_5417 := Real.log_le_sub_one_of_pos hx
  have heq : aux_sym_2158 k / k * (aux_sym_5464 k : ℝ) = (aux_sym_5464 k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold aux_sym_2158; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((aux_sym_9892 d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ aux_sym_5464 k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith

theorem aux_le_lem_3238 (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ aux_sym_5464 k := by
  have aux_sym_10280 := aux_lt_lem_781 k hk
  have hp := (aux_le_lem_4453 k hk).2.2.2.2
  have h3 := aux_le_lem_1470 k
  have aux_sym_5406 : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold aux_sym_5464
  omega

theorem log_le_lem_186 (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (aux_sym_5464 k) + k * Real.log (k + 1) + 2 ≤ aux_sym_5464 k / (12 * (k : ℝ) ^ 3) := by
  have hw := aux_lem_14249 k
  have aux_sym_6929 := aux_lt_lem_1203 k hk
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_11388 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_14704 : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have h_step_36469 : Real.log (aux_sym_5464 k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [aux_eq_lem_5515, Real.log_pow]
    exact mul_le_of_le_one_right h_step_14704 h_step_11388.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ aux_sym_5464 k := by
    have h_step_1329 := aux_le_lem_1470 k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) h_step_1329
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ aux_sym_5464 k := Nat.pow_le_pow_right (by norm_num) aux_sym_6929.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ aux_sym_5464 k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr

theorem aux_lt_lem_1145 (k s : ℕ) (hk : 1 ≤ k) : 0 < auxDef_12410 k s := by
  have hX2 := aux_le_lem_2225 k s hk
  have h_step_24650 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [aux_eq_lem_6606 k s hk]
  exact one_div_pos.mpr h_step_24650

theorem aux_sym_7589 : logDef_131 := by
  intro k s hk hs
  exact ⟨aux_lt_lem_596 k s hk hs, aux_lt_lem_1145 k s hk, aux_le_lem_727 k s hk hs, aux_lt_lem_353 k s hk hs, log_le_lem_208 k s hk hs, aux_le_lem_3238 k hk, log_le_lem_186 k hk⟩

end aux_sym_5167.aux_sym_10514
