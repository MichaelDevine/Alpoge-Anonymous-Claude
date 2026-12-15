module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs916

def polynomialRingsDef_1234 (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem core_arithmetic_le_lem_3614 (c : ℕ) : 1 ≤ polynomialRingsDef_1234 c := by
  unfold polynomialRingsDef_1234; nlinarith [Nat.zero_le c]

theorem core_arithmetic_le_lem_3834 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1) ^ 2) : m ≤ polynomialRingsDef_1234 c :=
  hm.trans (Nat.mul_le_mul_right _ hA)

theorem core_arithmetic_le_lem_6340 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1)) : m ≤ polynomialRingsDef_1234 c :=
  core_arithmetic_le_lem_3834 c hA (hm.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)))

theorem core_arithmetic_le_lem_6058 {T : ℝ} (hT : 2 ≤ T) : 100 * T ^ 2 ≤ T ^ 9 := by
  have h7 : (100 : ℝ) ≤ T ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 7)
  calc 100 * T ^ 2 ≤ T ^ 7 * T ^ 2 := by gcongr
    _ = T ^ 9 := by ring

theorem core_arithmetic_le_lem_1650 {T : ℝ} (hT : 2 ≤ T) (K : ℕ) : (100 * T ^ 2) ^ K ≤ T ^ (9 * K) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (core_arithmetic_le_lem_6058 hT) K

theorem core_arithmetic_le_lem_6498 {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem log_abs_ne_zero_lem {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k := by
  calc 2 * x ^ m ≤ x * x ^ m := by gcongr
    _ = x ^ (m + 1) := by ring
    _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) h

structure Data2 (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ polynomialRingsDef_1234 c ≤ lam
  val_fld_5394 : 0.96 * lam < lo
  val_fld_2630 : lo < hi
  hi_lt : hi < 1.09 * lam
  exp_le_lem_62 : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace Data2

variable {c : ℕ} {T lam lo hi S : ℝ} (h : Data2 c T lam lo hi S)
include h

theorem core_arithmetic_le_lem_3592 : 1 ≤ T := by linarith [h.two_le]

theorem core_arithmetic_le_lem_6600 : T ≤ lam := by
  have := pow_le_pow_right₀ h.core_arithmetic_le_lem_3592 (core_arithmetic_le_lem_3614 c)
  rw [pow_one] at this
  exact this.trans h.pow_le

theorem core_arithmetic_le_lem_5656 : 2 ≤ lam := h.two_le.trans h.core_arithmetic_le_lem_6600

theorem convex_measure_le_lem_4258 : 0 < lo := by linarith [h.val_fld_5394, h.core_arithmetic_le_lem_5656]

theorem artin_galois_le_lem_28 : 1 ≤ lo := by linarith [h.val_fld_5394, h.core_arithmetic_le_lem_5656]

theorem core_arithmetic_le_lem_5812 : 1 ≤ hi := by linarith [h.artin_galois_le_lem_28, h.val_fld_2630]

theorem core_arithmetic_le_lem_1890 : hi ≤ 2 * lam := by linarith [h.hi_lt, h.core_arithmetic_le_lem_5656]

theorem core_arithmetic_le_lem_6518 : hi ≤ lam ^ 2 := by nlinarith [h.core_arithmetic_le_lem_1890, h.core_arithmetic_le_lem_5656]

theorem core_arithmetic_le_lem_6396 : hi < 2 * lo := by linarith [h.hi_lt, h.val_fld_5394, h.core_arithmetic_le_lem_5656]

theorem convex_measure_le_lem_3748 : S ≤ T ^ (9 * (c + 1)) := h.scale ▸ core_arithmetic_le_lem_1650 h.two_le _

theorem core_arithmetic_le_lem_6776 : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem artin_galois_le_lem_2186 : 1 ≤ S := by nlinarith [h.core_arithmetic_le_lem_6776, h.two_le]

theorem core_arithmetic_le_lem_1930 : T ≤ S := by nlinarith [h.core_arithmetic_le_lem_6776, h.two_le]

theorem core_arithmetic_le_lem_4418 : S ≤ lam ^ (9 * (c + 1)) :=
  h.convex_measure_le_lem_3748.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.core_arithmetic_le_lem_6600 _)

theorem core_arithmetic_le_lem_906 : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul h.core_arithmetic_le_lem_4418 h.core_arithmetic_le_lem_6518 (by linarith [h.core_arithmetic_le_lem_5812]) (pow_nonneg (by linarith [h.core_arithmetic_le_lem_5656]) _)

theorem core_arithmetic_le_lem_1854 : 1 ≤ hi * S := by nlinarith [h.core_arithmetic_le_lem_5812, h.artin_galois_le_lem_2186]

theorem core_arithmetic_le_lem_1796 : lam ≤ lam ^ polynomialRingsDef_1234 c :=
  le_self_pow₀ (by linarith [h.core_arithmetic_le_lem_5656]) (by have := core_arithmetic_le_lem_3614 c; omega)

theorem core_arithmetic_le_lem_2790 : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ polynomialRingsDef_1234 c := by
  rw [← pow_mul]
  exact core_arithmetic_le_lem_6498 (by linarith [h.core_arithmetic_le_lem_5656]) (by linarith [h.core_arithmetic_le_lem_1854]) h.core_arithmetic_le_lem_906
    (core_arithmetic_le_lem_3834 c (A := 550000) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem core_arithmetic_le_lem_6616 : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.artin_galois_le_lem_2186]) (by nlinarith [h.core_arithmetic_le_lem_5812, h.artin_galois_le_lem_2186]) 50

theorem core_arithmetic_le_lem_166 : S ^ c ≤ T ^ polynomialRingsDef_1234 c :=
  core_arithmetic_le_lem_6498 h.core_arithmetic_le_lem_3592 (by linarith [h.artin_galois_le_lem_2186]) h.convex_measure_le_lem_3748 (core_arithmetic_le_lem_3834 c (A := 9) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem exp_le_lem_518 : (S * hi / lo) ^ c ≤ lo := by
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.convex_measure_le_lem_4258]
    nlinarith [mul_le_mul_of_nonneg_left h.core_arithmetic_le_lem_6396.le (by linarith [h.artin_galois_le_lem_2186] : (0 : ℝ) ≤ S)]
  have h_prime_mem_hyp_6 : (0 : ℝ) ≤ T ^ (9 * (c + 1)) := pow_nonneg (by linarith [h.two_le]) _
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.convex_measure_le_lem_3748, h.two_le]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.artin_galois_le_lem_2186]) (by linarith [h.core_arithmetic_le_lem_5812])) h.convex_measure_le_lem_4258.le
  have h3 : (S * hi / lo) ^ c ≤ T ^ ((9 * (c + 1) + 1) * c) :=
    core_arithmetic_le_lem_6498 h.core_arithmetic_le_lem_3592 h0 (h1.trans h2) le_rfl
  have h4 : 2 * T ^ ((9 * (c + 1) + 1) * c) ≤ T ^ polynomialRingsDef_1234 c :=
    log_abs_ne_zero_lem h.two_le (core_arithmetic_le_lem_3834 c (A := 10) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith [h.val_fld_5394, h.pow_le, h.core_arithmetic_le_lem_5656]

theorem core_arithmetic_le_lem_5110 : 2 * (hi * S) ^ c ≤ lam ^ polynomialRingsDef_1234 c := by
  have h1 : (hi * S) ^ c ≤ lam ^ ((9 * (c + 1) + 2) * c) :=
    core_arithmetic_le_lem_6498 (by linarith [h.core_arithmetic_le_lem_5656]) (by linarith [h.core_arithmetic_le_lem_1854]) h.core_arithmetic_le_lem_906 le_rfl
  have h2 : 2 * lam ^ ((9 * (c + 1) + 2) * c) ≤ lam ^ polynomialRingsDef_1234 c :=
    log_abs_ne_zero_lem h.core_arithmetic_le_lem_5656 (core_arithmetic_le_lem_3834 c (A := 11) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith

theorem core_arithmetic_le_lem_5276 : (hi * S) ^ c ≤ lam ^ polynomialRingsDef_1234 c := by
  have := h.core_arithmetic_le_lem_5110
  have : 0 ≤ (hi * S) ^ c := pow_nonneg (by linarith [h.core_arithmetic_le_lem_1854]) c
  linarith

theorem core_arithmetic_le_lem_328 : 4 * S ^ 20 ≤ lam ^ polynomialRingsDef_1234 c := by
  have h1 : S ^ 20 ≤ T ^ (9 * (c + 1) * 20) :=
    core_arithmetic_le_lem_6498 h.core_arithmetic_le_lem_3592 (by linarith [h.artin_galois_le_lem_2186]) h.convex_measure_le_lem_3748 le_rfl
  have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [h.two_le]
  have h2 : 4 * S ^ 20 ≤ T ^ (9 * (c + 1) * 20 + 2) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul h1 h4 (by norm_num) (pow_nonneg (by linarith [h.two_le]) _)
  have h3 : T ^ (9 * (c + 1) * 20 + 2) ≤ T ^ polynomialRingsDef_1234 c :=
    pow_le_pow_right₀ h.core_arithmetic_le_lem_3592 (core_arithmetic_le_lem_6340 c (A := 182) (by norm_num) (by omega))
  linarith [h.pow_le, h.core_arithmetic_le_lem_1796]

theorem core_arithmetic_eventually_lem_2 : S ^ 3 + 1 ≤ T ^ polynomialRingsDef_1234 c := by
  have h1 : S ^ 3 ≤ T ^ (9 * (c + 1) * 3) :=
    core_arithmetic_le_lem_6498 h.core_arithmetic_le_lem_3592 (by linarith [h.artin_galois_le_lem_2186]) h.convex_measure_le_lem_3748 le_rfl
  have h0 : 1 ≤ S ^ 3 := one_le_pow₀ h.artin_galois_le_lem_2186
  have h2 : 2 * T ^ (9 * (c + 1) * 3) ≤ T ^ polynomialRingsDef_1234 c :=
    log_abs_ne_zero_lem h.two_le (core_arithmetic_le_lem_6340 c (A := 28) (by norm_num) (by omega))
  linarith

theorem core_arithmetic_le_lem_1778 : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem polynomial_rings_le_lem : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ polynomialRingsDef_1234 c := by
  have h1 : S ^ 30 ≤ T ^ (9 * (c + 1) * 30) :=
    core_arithmetic_le_lem_6498 h.core_arithmetic_le_lem_3592 (by linarith [h.artin_galois_le_lem_2186]) h.convex_measure_le_lem_3748 le_rfl
  have h2 : 2 * T ^ (9 * (c + 1) * 30) ≤ T ^ polynomialRingsDef_1234 c :=
    log_abs_ne_zero_lem h.two_le (core_arithmetic_le_lem_6340 c (A := 271) (by norm_num) (by omega))
  have h_le_hyp_14602 : S ≤ S ^ 30 := le_self_pow₀ h.artin_galois_le_lem_2186 (by norm_num)
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_1778.trans h_le_hyp_14602) (by linarith [h.core_arithmetic_le_lem_5812])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ polynomialRingsDef_1234 c :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.core_arithmetic_le_lem_5656])
  nlinarith [h.core_arithmetic_le_lem_5656]

theorem log_le_lem_836 : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.core_arithmetic_le_lem_1778 (by linarith [h.core_arithmetic_le_lem_5812])).trans
    (le_self_pow₀ h.core_arithmetic_le_lem_1854 (by norm_num))

theorem log_le_lem_366 : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.core_arithmetic_le_lem_5656])).2 h.exp_le_lem_62

theorem core_arithmetic_le_lem_6122 : 10 ^ 5 ≤ T := by
  have h2 : (2 : ℝ) ^ polynomialRingsDef_1234 c ≤ lam := (pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le
  have h3 : (polynomialRingsDef_1234 c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (10 : ℝ) ^ 6 ≤ polynomialRingsDef_1234 c := by
    have : 10 ^ 6 ≤ polynomialRingsDef_1234 c := core_arithmetic_le_lem_3834 c le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have core_arithmetic_eq_lem_23628 : (10 : ℝ) ^ 6 * 0.6931471803 ≤ (polynomialRingsDef_1234 c : ℝ) * Real.log 2 :=
    mul_le_mul h4 h5.le (by norm_num) (by positivity)
  linarith [h.log_le_lem_366]

theorem log_le_lem_982 : Real.log ((hi * S) ^ 50) ≤ S := by
  have val_fld_5458 := h.core_arithmetic_le_lem_6122
  have hS := h.core_arithmetic_le_lem_6776
  rw [Real.log_pow, Real.log_mul (by linarith [h.core_arithmetic_le_lem_5812]) (by linarith [h.artin_galois_le_lem_2186])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.core_arithmetic_le_lem_5812]) h.core_arithmetic_le_lem_1890
    rw [Real.log_mul (by norm_num) (by linarith [h.core_arithmetic_le_lem_5656])] at e
    linarith [h.log_le_lem_366, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.artin_galois_le_lem_2186]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 val_fld_5458) (by linarith : (0 : ℝ) ≤ T)]

theorem core_arithmetic_le_lem_4212 : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S ≤ 1 / (4 * T) := by
  have val_fld_5458 := h.core_arithmetic_le_lem_6122
  have hS := h.core_arithmetic_le_lem_6776
  have val_fld_2864 : 0 < T := by linarith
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

theorem core_arithmetic_le_lem_1436 : 4 * artinGaloisDef_72 (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have val_fld_5458 := h.core_arithmetic_le_lem_6122
  have val_fld_2864 : 0 < T := by linarith
  unfold artinGaloisDef_72
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have matrix_linear_eq_lem_9940 : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have matrix_linear_eq_lem_662 : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem norm_le_of_poly_log_height_lem : tau_2 S ≤ (T ^ 4)⁻¹ := by
  unfold tau_2
  rw [inv_pow]
  have val_fld_2864 : 0 < T := by linarith [h.two_le]
  refine inv_anti₀ (by positivity) ?_
  calc T ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ val_fld_2864.le h.core_arithmetic_le_lem_1930 4
    _ ≤ S ^ 20 := pow_le_pow_right₀ h.artin_galois_le_lem_2186 (by norm_num)

theorem core_arithmetic_le_lem_5620 : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem core_arithmetic_le_lem_4678 : (T ^ polynomialRingsDef_1234 c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.artin_galois_le_lem_2186]) c) h.core_arithmetic_le_lem_166

end Data2

end AnalyticZeroFree.CoreArithmeticNs916
