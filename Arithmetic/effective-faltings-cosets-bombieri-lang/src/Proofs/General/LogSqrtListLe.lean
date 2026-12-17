module
public import Proofs.General.ExpLogLe10
public import Proofs.Prime.PrimeFinsetProdLe2
public import Proofs.General.LogListSumLe

@[expose] public section

namespace AuxNs3019

private theorem log_list_le_lem_2 (t : ℝ) (c : ℕ)
    (hc : ∀ a, a ≤ c → Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * t) :
    ∀ l : List ℕ, (∀ a ∈ l, a ≤ c) →
      Real.log ((l.map Nat.factorial).prod : ℝ) ≤ (padicValNat 2 (l.map Nat.factorial).prod : ℝ) * t
  | [], _ => by simp
  | a :: l, hl => by
    have ih := log_list_le_lem_2 t c hc l fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha := hc a (hl a List.mem_cons_self)
    have hQ : (l.map Nat.factorial).prod ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hQ' : ((l.map Nat.factorial).prod : ℝ) ≠ 0 := by exact_mod_cast hQ
    have hA : (a.factorial : ℝ) ≠ 0 := by positivity
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Real.log_mul hA hQ', padicValNat.mul (Nat.factorial_ne_zero a) hQ, Nat.cast_add]
    linarith

def auxDef_9254 : ℕ := 2 * (2 ^ 11000 + 4) ^ 2 + 4 ^ 50

private theorem of_log_list_lem (B : ℕ) (hB : ∀ b : ℕ, B ≤ b → ∀ a : ℕ, a ≤ b →
      Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10))
    (n m b : ℕ) (l : List ℕ) (hn : 2 * (B + 4) ^ 2 + 4 ^ 50 ≤ n) (h_step_15217 : 2 * m < n)
    (aux_sym_4348 : b + m ≤ n) (aux_sym_5417 : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (aux_sym_8200 : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  have h_step_25706 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h_step_13285 : B + 4 ≤ n := by nlinarith [Nat.zero_le (4 ^ 50)]
  have hmn : m ≤ n := by lia
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  set L := Real.log n with h_step_47527
  have hL : 100 * Real.log 2 ≤ L := by
    have h4 : ((4 : ℕ) : ℝ) ^ 50 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 50 ≤ n by lia)
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set lam := L / Real.log 2 with aux_sym_6910
  have h_step_29010 : Real.logb 2 n = lam := rfl
  rw [h_step_29010] at aux_sym_5417
  have h_step_41741 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have h_step_31157 : lam ≤ 3 / 2 * L := by
    rw [aux_sym_6910, div_le_iff₀ (by linarith)]; nlinarith
  have hk : (Nat.log 2 n : ℝ) ≤ lam := by
    have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by lia)
    have := Real.log_le_log (by positivity) h1
    push_cast at this
    rw [Real.log_pow] at this
    rw [aux_sym_6910, le_div_iff₀ (by linarith)]; linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set P := n.descFactorial m with hP
  have hP0 : P ≠ 0 := by rw [hP, Ne, Nat.descFactorial_eq_zero_iff_lt]; lia
  set K := padicValNat 2 P with hK
  have h_step_10229 : K ≤ m + Nat.log 2 n := log_le_lem_97 hmn
  have h_step_11496 : (K : ℝ) ≤ m + lam := by
    have : (K : ℝ) ≤ m + Nat.log 2 n := by exact_mod_cast h_step_10229
    linarith
  set c := max b (B + 4) with hc
  have h_step_30259 : B ≤ c := by omega
  have h_step_8279 : (4 : ℝ) ≤ c := by exact_mod_cast (show 4 ≤ c by omega)
  have aux_sym_7077 : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  set t := Real.log c - 9 / 10 with ht
  have h_step_16769 : 2 * Real.log 2 ≤ Real.log c := by
    rw [← h_step_25706]; exact Real.log_le_log (by norm_num) h_step_8279
  have aux_sym_9449 : 0 ≤ t := by linarith
  have h_step_14728 : t ≤ L - 9 / 10 := by
    have := Real.log_le_log (by linarith) aux_sym_7077
    linarith
  have aux_sym_10764 : Real.log (P : ℝ) ≤ K * t := by
    have := log_list_le_lem_2 t c (fun a ha => hB c h_step_30259 a ha) l
      (fun a ha => le_trans (hl a ha).2 (le_max_left _ _))
    rwa [aux_sym_8200] at this
  have aux_sym_8976 : m * (L - Real.log 2) ≤ Real.log (P : ℝ) := by
    have h1 : ((n + 1 - m) ^ m : ℕ) ≤ P := Nat.pow_sub_le_descFactorial n m
    have h_step_48525 : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ (P : ℝ) := by exact_mod_cast h1
    have h2 : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia)]; push_cast
      have : (2 * m : ℝ) < n := by exact_mod_cast h_step_15217
      linarith
    have h3 : ((n : ℝ) / 2) ^ m ≤ (P : ℝ) := le_trans (pow_le_pow_left₀ (by positivity) h2 m) h_step_48525
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_div aux_sym_1930.ne' (by norm_num)] at this
  have hE : m * (L - Real.log 2) ≤ (m + lam) * t :=
    le_trans aux_sym_8976 (le_trans aux_sym_10764 (mul_le_mul_of_nonneg_right h_step_11496 aux_sym_9449))
  have hF : (m + lam) * t ≤ (m + lam) * (L - 9 / 10) := mul_le_mul_of_nonneg_left h_step_14728 (by linarith)
  have h_step_21979 : (m : ℝ) ≤ 5 * lam * L := by
    have h1 : m * (9 / 10 - Real.log 2) ≤ lam * (L - 9 / 10) := by nlinarith
    have h2 : lam * (L - 9 / 10) ≤ lam * L := by nlinarith
    nlinarith
  have hG : L - Real.log 2 ≤ 11 / 10 * t := by
    have h1 : (m + lam) * t ≤ (11 / 10 * m) * t := mul_le_mul_of_nonneg_right (by linarith) aux_sym_9449
    have h2 : (m : ℝ) * (L - Real.log 2) ≤ m * (11 / 10 * t) := by nlinarith
    exact le_of_mul_le_mul_left h2 hm0
  rcases lt_or_ge b (B + 4) with h_step_12549 | h_step_12549
  ·
    have h_step_31434 : c = B + 4 := by omega
    have hnB : ((2 * (B + 4) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (B + 4) ^ 2 ≤ n by lia)
    have := Real.log_le_log (by positivity) hnB
    push_cast at this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [h_step_31434] at h_step_16769 ht
    push_cast at this h_step_16769 ht
    linarith
  ·
    have hcb : c = b := by omega
    rw [hcb] at ht h_step_16769
    have aux_sym_989 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hdvd : b.factorial ∣ P := by
      rw [← aux_sym_8200]; exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
    have hvb : padicValNat 2 b.factorial ≤ K :=
      (padicValNat_dvd_iff_le hP0).1 (((padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).2 le_rfl).trans hdvd)
    have hlb : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by lia)
    have h_step_20824 : b ≤ m + 2 * Nat.log 2 n + 1 := by
      have := log_le_lem_273 b
      lia
    have h_step_25814 : (b : ℝ) ≤ m + 2 * Nat.log 2 n + 1 := by exact_mod_cast h_step_20824
    have aux_sym_9303 : 1 ≤ L := by linarith
    have h_step_40477 : lam * L ≤ 3 / 2 * L * L := mul_le_mul_of_nonneg_right h_step_31157 (by linarith)
    have h_step_49257 : (m : ℝ) ≤ 5 * (lam * L) := by linarith
    have h_step_14446 : L ≤ L * L := le_mul_of_one_le_right (by linarith) aux_sym_9303
    have h_step_50757 : (b : ℝ) ≤ 12 * L ^ 2 := by rw [sq]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt L := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg L
    have hsL : s ^ 2 = L := hs ▸ Real.sq_sqrt (by linarith)
    have h_step_41461 : 8 ≤ s := by
      by_contra hlt
      have h_step_21241 : s * s < 8 * 8 := mul_self_lt_mul_self hs0 (lt_of_not_ge hlt)
      rw [sq] at hsL
      linarith
    have h_step_37051 : Real.log b ≤ Real.log 12 + 4 * Real.log s := by
      have h1 : (b : ℝ) ≤ 12 * s ^ 4 := by
        have : s ^ 4 = L ^ 2 := by rw [← hsL]; ring
        rw [this]; exact h_step_50757
      have := Real.log_le_log aux_sym_989 h1
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hss : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right h_step_41461 hs0
    have h_step_47730 : s * s = L := by rw [← hsL, sq]
    linarith

theorem of_list_prod_lem (n m b : ℕ) (l : List ℕ) (hn : auxDef_9254 ≤ n) (h_step_15217 : 2 * m < n)
    (aux_sym_4348 : b + m ≤ n) (aux_sym_5417 : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (aux_sym_8200 : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  exact of_log_list_lem (2 ^ 11000) (fun _ hc _ ha => log_le_lem_264 hc ha) n m b l hn h_step_15217 aux_sym_4348 aux_sym_5417
    hl hbl aux_sym_8200

end AuxNs3019
