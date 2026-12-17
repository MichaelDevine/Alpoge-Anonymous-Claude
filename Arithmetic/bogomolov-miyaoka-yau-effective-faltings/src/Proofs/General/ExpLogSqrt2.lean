import Proofs.Measure.MeasureZmodPrime4

noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
namespace ExpLogNs12

def aux_sym_7388 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def auxDef_2364 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * aux_sym_7388 b k + 2 * b)
def aux_sym_1700 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * aux_sym_7388 b k ^ (b + 2)) ^ (8 * n ^ 2)
def aux_sym_4386 (b n k : ℕ) : ℕ := 7 * n * aux_sym_1700 b n k * b * aux_sym_7388 b k ^ 3 * auxDef_2364 b n k ^ 2

theorem aux_eq_lem_12913 (b n k : ℕ) :
    aux_decl_712 b n k = 100 * b * n * aux_sym_7388 b k ^ 3 * auxDef_2364 b n k * aux_sym_4386 b n k ^ (2 * b) + 100 := rfl

theorem aux_lem_20099 (b k : ℕ) : (aux_sym_7388 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold aux_sym_7388; push_cast; ring

theorem aux_eq_lem_1243 (b n k : ℕ) : (auxDef_2364 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (aux_sym_7388 b k : ℝ) + 2 * b) := by
  unfold auxDef_2364; push_cast; ring

theorem aux_eq_lem_8988 (b n k : ℕ) : (aux_sym_1700 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (aux_sym_7388 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold aux_sym_1700; push_cast; ring

theorem aux_lem_28402 (b n k : ℕ) : (aux_sym_4386 b n k : ℝ) =
    7 * n * (aux_sym_1700 b n k : ℝ) * b * (aux_sym_7388 b k : ℝ) ^ 3 * (auxDef_2364 b n k : ℝ) ^ 2 := by
  unfold aux_sym_4386; push_cast; ring

theorem aux_lem_25776 (b n k : ℕ) : (aux_decl_712 b n k : ℝ) =
    100 * b * n * (aux_sym_7388 b k : ℝ) ^ 3 * (auxDef_2364 b n k : ℝ) * (aux_sym_4386 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [aux_eq_lem_12913]; push_cast; ring

theorem aux_eq_lem_3234 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem aux_eq_lem_15755 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem aux_le_lem_9701 (hC : auxDef_987) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (aux_sym_7388 b k : ℝ) * auxDef_11389 b k := by
  have h_step_25814 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h_step_53081 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := aux_lem_20099 b k
  have h_step_4308 : 0 < (aux_sym_7388 b k : ℝ) := by rw [hE]; positivity
  generalize h_step_21196 : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have aux_sym_9176 : 0 ≤ C := hc0.trans hc1
  have aux_sym_6142 : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg aux_sym_9176 aux_sym_6142) aux_sym_6142]
  have h1 : 100 * ((b:ℝ) + 1) ≤ aux_sym_7388 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (aux_sym_10846 b * k + 1) ≤ aux_sym_7388 b k := by
    rw [hE]
    calc (k:ℝ) * (aux_sym_10846 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (aux_sym_10846 b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 aux_sym_6142])
  have heq : auxDef_11389 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (aux_sym_10846 b * k + 1))) := rfl
  have aux_sym_2099 : 1 / (aux_sym_7388 b k : ℝ) ≤ auxDef_11389 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ h_step_4308]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ h_step_4308] at aux_sym_2099; linarith

theorem exp_le_lem_48 {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (h_step_42209 : 1 ≤ E * e) :
    20 ≤ logSqrtDef_6 b n e ∧ logSqrtDef_6 b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (logSqrtDef_6 b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have h_step_25814 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h_step_17956 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have h_step_15621 : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have aux_sym_5417 : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have h_step_46413 : 0 ≤ Real.log (1 / e) := Real.log_nonneg h_step_15621
  have h_step_17757 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have h_step_28886 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : logSqrtDef_6 b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have h_step_13604 : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize h_step_48459 : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA h_step_13604
  have h_step_14704 : 0 ≤ L := by
    rw [← h_step_48459]; exact add_nonneg (mul_nonneg (by positivity) h_step_46413) (mul_nonneg (by positivity) h_step_28886)
  have h_step_36174 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left h_step_17757 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← h_step_48459]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have h_step_21979 : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have aux_sym_3668 : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt h_step_14704]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : logSqrtDef_6 b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left aux_sym_3668 (by positivity)
    calc Real.exp (logSqrtDef_6 b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h_step_13604 _

theorem aux_le_lem_2003 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (h_step_42209 : 1 ≤ E * e)
    (h_step_17246 : 20 ≤ logSqrtDef_6 b n e) (h_step_15842 : logSqrtDef_6 b n e ≤ Ab) (h_step_29535 : 1 ≤ H * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * auxDef_3513 b n e := by
  have h_step_25814 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [auxDef_3513, auxDef_6095, auxDef_5702]
  generalize h_step_46096 : logSqrtDef_6 b n e = A at h_step_17246 h_step_15842 h_step_29535 ⊢
  generalize h_step_35543 : Real.exp (-A ^ 2 / 2) = Z at h_step_29535 ⊢
  have h_step_37854 : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have aux_sym_989 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have aux_sym_1930 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ h_step_29535) (one_le_pow₀ h_step_42209)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ h_step_37854]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := aux_eq_lem_15755 _ _ _ _ b

theorem le_of_exp_lem_5 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (h_step_42209 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (h_step_17246 : 20 ≤ logSqrtDef_6 b n e) (h_step_15842 : logSqrtDef_6 b n e ≤ Ab) (h_step_29535 : 1 ≤ H * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (auxDef_6095 b n e * (e * auxDef_5702 b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have h_step_25814 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [auxDef_6095, auxDef_5702]
  generalize h_step_46096 : logSqrtDef_6 b n e = A at h_step_17246 h_step_15842 h_step_29535 ⊢
  generalize h_step_35543 : Real.exp (-A ^ 2 / 2) = Z at h_step_29535 ⊢
  have h_step_1054 : 0 < Z := by rw [← h_step_35543]; exact Real.exp_pos _
  have h_step_37854 : 0 < A := by linarith
  have h_step_50891 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have aux_sym_989 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have aux_sym_1930 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    aux_eq_lem_3234 _ _ _ _ _ b
  have aux_sym_4295 : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, aux_sym_4295]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_42209) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ h_step_29535) (one_le_pow₀ h_step_42209)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ h_step_37854]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ h_step_25814)) (one_le_pow₀ hE)) (one_le_pow₀ h_step_50891)
  rw [div_le_iff₀ hD]
  have aux_sym_9715 : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 aux_sym_9715
  linarith

end ExpLogNs12

set_option maxHeartbeats 1000000 in
open ExpLogNs12 in
theorem aux_lem_2141 : auxDef_10635 := by
  intro hC b n k hb hn hk
  have h_step_25814 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have h_step_42209 := aux_le_lem_9701 hC hb hk
  generalize h_step_6029 : (aux_sym_7388 b k : ℝ) = E at h_step_42209
  have h_step_4308 : (0:ℝ) ≤ E := by rw [← h_step_6029]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg h_step_4308 (sub_nonneg.2 he1)]
  obtain ⟨h_step_17246, h_step_15842, h_step_17395⟩ := exp_le_lem_48 hb hn he0 he1 h_step_42209
  have h_step_30895 := aux_eq_lem_1243 b n k
  have h_step_3871 := aux_eq_lem_8988 b n k
  have h_step_43800 := aux_lem_28402 b n k
  have hF := aux_lem_25776 b n k
  rw [h_step_6029] at h_step_30895 h_step_3871 h_step_43800 hF
  rw [← h_step_30895] at h_step_15842
  rw [← h_step_3871] at h_step_17395
  generalize (auxDef_2364 b n k : ℝ) = Ab at h_step_15842 h_step_30895 h_step_43800 hF
  generalize (aux_sym_1700 b n k : ℝ) = H at h_step_17395 h_step_3871 h_step_43800
  generalize (aux_sym_4386 b n k : ℝ) = Y at h_step_43800 hF
  generalize (aux_decl_712 b n k : ℝ) = F at hF ⊢
  generalize he : auxDef_11389 b k = e at *
  have h_step_37854 : 0 < logSqrtDef_6 b n e := by linarith
  have h_step_50891 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (logSqrtDef_6 b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans h_step_17395
  have h_step_29535 : 1 ≤ H * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2) := by
    have h0 : Real.exp (logSqrtDef_6 b n e ^ 2 / 2) * Real.exp (-(logSqrtDef_6 b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show logSqrtDef_6 b n e ^ 2 / 2 + -(logSqrtDef_6 b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right h_step_17395 (Real.exp_pos _).le
  have aux_sym_6589 := aux_le_lem_2003 hb hn he0 h_step_42209 h_step_17246 h_step_15842 h_step_29535
  have hx := le_of_exp_lem_5 hb hn he0 h_step_42209 hE hH h_step_17246 h_step_15842 h_step_29535
  rw [← h_step_43800] at aux_sym_6589 hx
  have hY : 1 ≤ Y := by
    rw [h_step_43800]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) h_step_25814)
      (one_le_pow₀ hE)) (one_le_pow₀ h_step_50891)
  have h_step_5484 : 1 ≤ Y ^ b := one_le_pow₀ hY
  have h_step_16003 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have aux_sym_9715 : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le h_step_25814 hnR
  have aux_sym_2947 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have aux_sym_3652 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have aux_sym_7333 : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_9715 aux_sym_3652) h_step_16003)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_9715 aux_sym_2947) h_step_16003)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le aux_sym_9715 aux_sym_3652) h_step_50891) h_step_5484)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le aux_sym_9715 h_step_16003)
  have h_step_35330 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE h_step_50891)
  have h_step_8819 : 1 ≤ Ab / logSqrtDef_6 b n e := by rw [le_div_iff₀ h_step_37854]; linarith
  have h_step_31800 : e / logSqrtDef_6 b n e ≤ 1 := by rw [div_le_iff₀ h_step_37854]; linarith
  have h_step_12390 : 0 ≤ e / logSqrtDef_6 b n e := by positivity
  have h_step_5600 : e * (e / logSqrtDef_6 b n e) ≤ 1 := (mul_le_of_le_one_left h_step_12390 he1).trans h_step_31800
  have h_step_1679 : 0 ≤ e * (e / logSqrtDef_6 b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / logSqrtDef_6 b n e) * (E * e) := one_le_mul_of_one_le_of_one_le h_step_8819 h_step_42209
      _ = Ab * E * (e / logSqrtDef_6 b n e) := by ring
      _ ≤ F * (e / logSqrtDef_6 b n e) := mul_le_mul_of_nonneg_right (by linarith) h_step_12390
  · have aux_sym_10642 : 0 ≤ auxDef_3513 b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * auxDef_3513 b n e :=   aux_sym_6589
      _ = (2 * Y ^ b) * (auxDef_3513 b n e /    2) := by ring
      _ ≤ F * (auxDef_3513 b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : auxDef_11294 b n e = max 3 (8 / (e * (e * (e / logSqrtDef_6 b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h_step_21241 := one_le_mul_of_one_le_of_one_le h_step_8819 (one_le_pow₀ (n := 3) h_step_42209)
      calc (8:ℝ) ≤ 8 * ((Ab / logSqrtDef_6 b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / logSqrtDef_6 b n e))) := by ring
        _ ≤ F * (e * (e * (e / logSqrtDef_6 b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : auxDef_2818 b n e = max 2 (|sqrtDef_23 b n e + e * (e / logSqrtDef_6 b n e)| + 2) := rfl
      have hr : sqrtDef_23 b n e = max (5 * auxDef_5702 b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (auxDef_6095 b n e * (e * auxDef_5702 b n e) ^ b)))) := rfl
      have h_step_43866 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (auxDef_6095 b n e * (e * auxDef_5702 b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [h_step_43866]))
          _ = _ := Real.sqrt_sq (by linarith)
      have h_step_13830 : auxDef_5702 b n e ≤ 1 := by unfold auxDef_5702; exact h_step_31800
      have h_step_22640 : 0 ≤ sqrtDef_23 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : sqrtDef_23 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg h_step_22640 h_step_1679)]
      linarith

end aux_sym_5167.E.aux_sym_5792
