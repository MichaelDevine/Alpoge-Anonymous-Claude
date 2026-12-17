module
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.ExpLogNs9

def aux_sym_10904 (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem aux_le_lem_5511 (c : ℕ) : 1 ≤ aux_sym_10904 c := by
  unfold aux_sym_10904; nlinarith [Nat.zero_le c]

theorem aux_le_lem_5848 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1) ^ 2) : m ≤ aux_sym_10904 c :=
  hm.trans (Nat.mul_le_mul_right _ hA)

theorem aux_le_lem_9937 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1)) : m ≤ aux_sym_10904 c :=
  aux_le_lem_5848 c hA (hm.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)))

theorem aux_le_lem_9543 {T : ℝ} (hT : 2 ≤ T) : 100 * T ^ 2 ≤ T ^ 9 := by
  have h7 : (100 : ℝ) ≤ T ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 7)
  calc 100 * T ^ 2 ≤ T ^ 7 * T ^ 2 := by gcongr
    _ = T ^ 9 := by ring

theorem aux_le_lem_2402 {T : ℝ} (hT : 2 ≤ T) (K : ℕ) : (100 * T ^ 2) ^ K ≤ T ^ (9 * K) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (aux_le_lem_9543 hT) K

theorem aux_le_lem_10189 {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem aux_le_lem_1592 {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k := by
  calc 2 * x ^ m ≤ x * x ^ m := by gcongr
    _ = x ^ (m + 1) := by ring
    _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) h

structure AuxStruct29 (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ aux_sym_10904 c ≤ lam
  fld_2375 : 0.96 * lam < lo
  aux_sym_4443 : lo < hi
  hi_lt : hi < 1.09 * lam
  aux_sym_1290 : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace AuxStruct29

variable {c : ℕ} {T lam lo hi S : ℝ} (h : AuxStruct29 c T lam lo hi S)
include h

theorem aux_le_lem_5472 : 1 ≤ T := by linarith [h.two_le]

theorem aux_le_lem_10352 : T ≤ lam := by
  have := pow_le_pow_right₀ h.aux_le_lem_5472 (aux_le_lem_5511 c)
  rw [pow_one] at this
  exact this.trans h.pow_le

theorem aux_le_lem_8903 : 2 ≤ lam := h.two_le.trans h.aux_le_lem_10352

theorem aux_sym_10720 : 0 < lo := by linarith [h.fld_2375, h.aux_le_lem_8903]

theorem aux_le_lem_141 : 1 ≤ lo := by linarith [h.fld_2375, h.aux_le_lem_8903]

theorem aux_le_lem_9163 : 1 ≤ hi := by linarith [h.aux_le_lem_141, h.aux_sym_4443]

theorem aux_le_lem_2824 : hi ≤ 2 * lam := by linarith [h.hi_lt, h.aux_le_lem_8903]

theorem aux_le_lem_10233 : hi ≤ lam ^ 2 := by nlinarith [h.aux_le_lem_2824, h.aux_le_lem_8903]

theorem aux_lt_lem_1274 : hi < 2 * lo := by linarith [h.hi_lt, h.fld_2375, h.aux_le_lem_8903]

theorem aux_sym_9409 : S ≤ T ^ (9 * (c + 1)) := h.scale ▸ aux_le_lem_2402 h.two_le _

theorem aux_le_lem_10605 : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem aux_le_lem_6207 : 1 ≤ S := by nlinarith [h.aux_le_lem_10605, h.two_le]

theorem aux_le_lem_2878 : T ≤ S := by nlinarith [h.aux_le_lem_10605, h.two_le]

theorem aux_le_lem_6813 : S ≤ lam ^ (9 * (c + 1)) :=
  h.aux_sym_9409.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.aux_le_lem_10352 _)

theorem aux_le_lem_1270 : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul h.aux_le_lem_6813 h.aux_le_lem_10233 (by linarith [h.aux_le_lem_9163]) (pow_nonneg (by linarith [h.aux_le_lem_8903]) _)

theorem aux_le_lem_2771 : 1 ≤ hi * S := by nlinarith [h.aux_le_lem_9163, h.aux_le_lem_6207]

theorem aux_le_lem_2680 : lam ≤ lam ^ aux_sym_10904 c :=
  le_self_pow₀ (by linarith [h.aux_le_lem_8903]) (by have := aux_le_lem_5511 c; omega)

theorem aux_lem_13516 : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ aux_sym_10904 c := by
  rw [← pow_mul]
  exact aux_le_lem_10189 (by linarith [h.aux_le_lem_8903]) (by linarith [h.aux_le_lem_2771]) h.aux_le_lem_1270
    (aux_le_lem_5848 c (A := 550000) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem aux_le_lem_10369 : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.aux_le_lem_6207]) (by nlinarith [h.aux_le_lem_9163, h.aux_le_lem_6207]) 50

theorem aux_le_lem_193 : S ^ c ≤ T ^ aux_sym_10904 c :=
  aux_le_lem_10189 h.aux_le_lem_5472 (by linarith [h.aux_le_lem_6207]) h.aux_sym_9409 (aux_le_lem_5848 c (A := 9) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem aux_le_lem_8110 : (S * hi / lo) ^ c ≤ lo := by
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.aux_sym_10720]
    nlinarith [mul_le_mul_of_nonneg_left h.aux_lt_lem_1274.le (by linarith [h.aux_le_lem_6207] : (0 : ℝ) ≤ S)]
  have h_step_18917 : (0 : ℝ) ≤ T ^ (9 * (c + 1)) := pow_nonneg (by linarith [h.two_le]) _
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.aux_sym_9409, h.two_le]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.aux_le_lem_6207]) (by linarith [h.aux_le_lem_9163])) h.aux_sym_10720.le
  have h3 : (S * hi / lo) ^ c ≤ T ^ ((9 * (c + 1) + 1) * c) :=
    aux_le_lem_10189 h.aux_le_lem_5472 h0 (h1.trans h2) le_rfl
  have h4 : 2 * T ^ ((9 * (c + 1) + 1) * c) ≤ T ^ aux_sym_10904 c :=
    aux_le_lem_1592 h.two_le (aux_le_lem_5848 c (A := 10) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith [h.fld_2375, h.pow_le, h.aux_le_lem_8903]

theorem aux_le_lem_7940 : 2 * (hi * S) ^ c ≤ lam ^ aux_sym_10904 c := by
  have h1 : (hi * S) ^ c ≤ lam ^ ((9 * (c + 1) + 2) * c) :=
    aux_le_lem_10189 (by linarith [h.aux_le_lem_8903]) (by linarith [h.aux_le_lem_2771]) h.aux_le_lem_1270 le_rfl
  have h2 : 2 * lam ^ ((9 * (c + 1) + 2) * c) ≤ lam ^ aux_sym_10904 c :=
    aux_le_lem_1592 h.aux_le_lem_8903 (aux_le_lem_5848 c (A := 11) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith

theorem aux_le_lem_8201 : (hi * S) ^ c ≤ lam ^ aux_sym_10904 c := by
  have := h.aux_le_lem_7940
  have : 0 ≤ (hi * S) ^ c := pow_nonneg (by linarith [h.aux_le_lem_2771]) c
  linarith

theorem aux_le_lem_424 : 4 * S ^ 20 ≤ lam ^ aux_sym_10904 c := by
  have h1 : S ^ 20 ≤ T ^ (9 * (c + 1) * 20) :=
    aux_le_lem_10189 h.aux_le_lem_5472 (by linarith [h.aux_le_lem_6207]) h.aux_sym_9409 le_rfl
  have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [h.two_le]
  have h2 : 4 * S ^ 20 ≤ T ^ (9 * (c + 1) * 20 + 2) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul h1 h4 (by norm_num) (pow_nonneg (by linarith [h.two_le]) _)
  have h3 : T ^ (9 * (c + 1) * 20 + 2) ≤ T ^ aux_sym_10904 c :=
    pow_le_pow_right₀ h.aux_le_lem_5472 (aux_le_lem_9937 c (A := 182) (by norm_num) (by omega))
  linarith [h.pow_le, h.aux_le_lem_2680]

theorem aux_le_lem_46 : S ^ 3 + 1 ≤ T ^ aux_sym_10904 c := by
  have h1 : S ^ 3 ≤ T ^ (9 * (c + 1) * 3) :=
    aux_le_lem_10189 h.aux_le_lem_5472 (by linarith [h.aux_le_lem_6207]) h.aux_sym_9409 le_rfl
  have h0 : 1 ≤ S ^ 3 := one_le_pow₀ h.aux_le_lem_6207
  have h2 : 2 * T ^ (9 * (c + 1) * 3) ≤ T ^ aux_sym_10904 c :=
    aux_le_lem_1592 h.two_le (aux_le_lem_9937 c (A := 28) (by norm_num) (by omega))
  linarith

theorem aux_le_lem_2645 : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem aux_sym_33 : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ aux_sym_10904 c := by
  have h1 : S ^ 30 ≤ T ^ (9 * (c + 1) * 30) :=
    aux_le_lem_10189 h.aux_le_lem_5472 (by linarith [h.aux_le_lem_6207]) h.aux_sym_9409 le_rfl
  have h2 : 2 * T ^ (9 * (c + 1) * 30) ≤ T ^ aux_sym_10904 c :=
    aux_le_lem_1592 h.two_le (aux_le_lem_9937 c (A := 271) (by norm_num) (by omega))
  have h_step_52864 : S ≤ S ^ 30 := le_self_pow₀ h.aux_le_lem_6207 (by norm_num)
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.aux_le_lem_2645.trans h_step_52864) (by linarith [h.aux_le_lem_9163])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ aux_sym_10904 c :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.aux_le_lem_8903])
  nlinarith [h.aux_le_lem_8903]

theorem aux_le_lem_5419 : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.aux_le_lem_2645 (by linarith [h.aux_le_lem_9163])).trans
    (le_self_pow₀ h.aux_le_lem_2771 (by norm_num))

theorem aux_sym_2587 : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.aux_le_lem_8903])).2 h.aux_sym_1290

theorem aux_lem_30024 : 10 ^ 5 ≤ T := by
  have h2 : (2 : ℝ) ^ aux_sym_10904 c ≤ lam := (pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le
  have h3 : (aux_sym_10904 c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (10 : ℝ) ^ 6 ≤ aux_sym_10904 c := by
    have : 10 ^ 6 ≤ aux_sym_10904 c := aux_le_lem_5848 c le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have aux_sym_10106 : (10 : ℝ) ^ 6 * 0.6931471803 ≤ (aux_sym_10904 c : ℝ) * Real.log 2 :=
    mul_le_mul h4 h5.le (by norm_num) (by positivity)
  linarith [h.aux_sym_2587]

theorem log_le_lem_519 : Real.log ((hi * S) ^ 50) ≤ S := by
  have aux_sym_8951 := h.aux_lem_30024
  have hS := h.aux_le_lem_10605
  rw [Real.log_pow, Real.log_mul (by linarith [h.aux_le_lem_9163]) (by linarith [h.aux_le_lem_6207])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.aux_le_lem_9163]) h.aux_le_lem_2824
    rw [Real.log_mul (by norm_num) (by linarith [h.aux_le_lem_8903])] at e
    linarith [h.aux_sym_2587, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.aux_le_lem_6207]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 aux_sym_8951) (by linarith : (0 : ℝ) ≤ T)]

theorem aux_sym_6813 : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S ≤ 1 / (4 * T) := by
  have aux_sym_8951 := h.aux_lem_30024
  have hS := h.aux_le_lem_10605
  have aux_sym_4786 : 0 < T := by linarith
  have a : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) hS
  have b : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) ≤ 1 / (5 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (1 / (5 * T)) ^ 2 = 4 * (100 * T ^ 2)⁻¹ := by field_simp; ring
    rw [e]
    have : (0 : ℝ) ≤ (100 * T ^ 2)⁻¹ := by positivity
    linarith
  have c' : 1 / S ≤ 1 / (20 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e : 1 / (5 * T) + 1 / (20 * T) = 1 / (4 * T) := by field_simp; ring
  linarith

theorem aux_le_lem_2080 : 4 * aux_sym_406 (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have aux_sym_8951 := h.aux_lem_30024
  have aux_sym_4786 : 0 < T := by linarith
  unfold aux_sym_406
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have aux_sym_7858 : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have aux_sym_755 : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [aux_sym_7858, aux_sym_755]
    have aux_sym_10106 : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem aux_le_lem_2934 : aux_sym_358 S ≤ (T ^ 4)⁻¹ := by
  unfold aux_sym_358
  rw [inv_pow]
  have aux_sym_4786 : 0 < T := by linarith [h.two_le]
  refine inv_anti₀ (by positivity) ?_
  calc T ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ aux_sym_4786.le h.aux_le_lem_2878 4
    _ ≤ S ^ 20 := pow_le_pow_right₀ h.aux_le_lem_6207 (by norm_num)

theorem aux_le_lem_8851 : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem aux_le_lem_7245 : (T ^ aux_sym_10904 c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.aux_le_lem_6207]) c) h.aux_le_lem_193

end AuxStruct29

end aux_sym_9833.ExpLogNs9
