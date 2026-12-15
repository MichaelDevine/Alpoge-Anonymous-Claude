module

public import Proofs.ArtinGalois.ArtinGaloisNs2358ArtinGalois2216

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs2102

variable {B T : ℝ}

def CoreArithmeticNs3042 (B T x : ℝ) (i j : ℕ) : Prop := 0 ≤ x ∧ x ≤ B ^ i * T ^ j

theorem CoreArithmeticNs3042.mono (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j i' j' : ℕ} (h : CoreArithmeticNs3042 B T x i j)
    (hi : i ≤ i') (hj : j ≤ j') : CoreArithmeticNs3042 B T x i' j' :=
  ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ (by linarith) hj)
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))⟩

theorem CoreArithmeticNs3042.mul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : CoreArithmeticNs3042 B T x i j)
    (hy : CoreArithmeticNs3042 B T y k l) : CoreArithmeticNs3042 B T (x * y) (i + k) (j + l) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ (B ^ i * T ^ j) * (B ^ k * T ^ l) :=
        mul_le_mul hx.2 hy.2 hy.1 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = B ^ (i + k) * T ^ (j + l) := by ring

theorem CoreArithmeticNs3042.add (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : CoreArithmeticNs3042 B T x i j)
    (hy : CoreArithmeticNs3042 B T y k l) : CoreArithmeticNs3042 B T (x + y) (max i k) (max j l + 1) := by
  have hx' := hx.mono hB hT (le_max_left i k) (le_max_left j l)
  have hy' := hy.mono hB hT (le_max_right i k) (le_max_right j l)
  have h0 : 0 ≤ B ^ max i k * T ^ max j l :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ B ^ max i k * T ^ max j l + B ^ max i k * T ^ max j l := add_le_add hx'.2 hy'.2
    _ ≤ T * (B ^ max i k * T ^ max j l) := by nlinarith
    _ = B ^ max i k * T ^ (max j l + 1) := by ring

theorem CoreArithmeticNs3042.pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : CoreArithmeticNs3042 B T x i j) (n : ℕ) :
    CoreArithmeticNs3042 B T (x ^ n) (i * n) (j * n) := by
  refine ⟨pow_nonneg hx.1 n, ?_⟩
  calc x ^ n ≤ (B ^ i * T ^ j) ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    _ = B ^ (i * n) * T ^ (j * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem CoreArithmeticNs3042.polynomial_rings_le_lem_446 (hT : 2 ≤ T) (a : ℕ) : CoreArithmeticNs3042 B T (T ^ a) 0 a :=
  ⟨pow_nonneg (by linarith) a, by simp⟩

theorem CoreArithmeticNs3042.ArtinGaloisStruct12 (hB : 1 ≤ B) : CoreArithmeticNs3042 B T B 1 0 := ⟨by linarith, by simp⟩

theorem CoreArithmeticNs3042.small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ T) : CoreArithmeticNs3042 B T x 0 1 :=
  ⟨h0, by simpa using h⟩

theorem CoreArithmeticNs3042.core_arithmetic_le_lem_78 {x y : ℝ} {i j : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : CoreArithmeticNs3042 B T y i j) :
    CoreArithmeticNs3042 B T x i j :=
  ⟨h0, h.trans hy.2⟩

theorem CoreArithmeticNs3042.log_eq_lem_2 {x : ℝ} {i j : ℕ} (h1 : 1 ≤ x) (hx : CoreArithmeticNs3042 B T x i j) :
    CoreArithmeticNs3042 B T (Real.log x) i j :=
  hx.core_arithmetic_le_lem_78 (Real.log_nonneg h1) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem CoreArithmeticNs3042.matrix_linear_ne_zero_lem_8 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : CoreArithmeticNs3042 B T x i j)
    (hy : CoreArithmeticNs3042 B T y k l) : CoreArithmeticNs3042 B T (x / y⁻¹) (i + k) (j + l) := by
  rw [div_inv_eq_mul]
  exact hx.mul hB hT hy

theorem CoreArithmeticNs3042.core_arithmetic_prop_lem_3788 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ}
    (hx : CoreArithmeticNs3042 B T x i j) (hy : CoreArithmeticNs3042 B T y k l) (n : ℕ) :
    CoreArithmeticNs3042 B T (x / y⁻¹ ^ n) (i + k * n) (j + l * n) := by
  rw [inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hy.pow hB hT n)

theorem CoreArithmeticNs3042.core_arithmetic_prop_lem_1062 (hB : 1 ≤ B) (hT : 2 ≤ T) {x y z : ℝ} {i j k l : ℕ}
    (hx : CoreArithmeticNs3042 B T x i j) (hyz : CoreArithmeticNs3042 B T (y * z) k l) (n : ℕ) :
    CoreArithmeticNs3042 B T (x / (y⁻¹ / z) ^ n) (i + k * n) (j + l * n) := by
  rw [div_eq_mul_inv y⁻¹, ← mul_inv, inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hyz.pow hB hT n)

theorem CoreArithmeticNs3042.polynomial_rings_eq_lem_56 (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : CoreArithmeticNs3042 B T x i j) {c' : ℕ}
    (hi : i ≤ c') (hj : j ≤ c') : x ≤ (B * T) ^ c' := by
  rw [mul_pow]
  exact (hx.mono hB hT hi hj).2

theorem CoreArithmeticNs3042.core_arithmetic_le_lem_110 (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : CoreArithmeticNs3042 B T x i j) {m : ℕ}
    (hi : i ≤ 1) (hj : j ≤ m) : x ≤ B * T ^ m := by
  simpa using (hx.mono hB hT hi hj).2

theorem core_arithmetic_le_lem_2894 {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x / y⁻¹ := by
  rw [div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le hx hy

theorem core_arithmetic_le_lem_3392 {x y N : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) (hN : 1 ≤ N) :
    1 ≤ x / (31 * y⁻¹ / N) ∧ x / (31 * y⁻¹ / N) ≤ x * (N * y) := by
  have e : x / (31 * y⁻¹ / N) = x * (N * y) / 31 := by
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h1 : 31 ≤ N * y := by nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ y)]
  have h2 : 31 ≤ x * (N * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ N * y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem core_arithmetic_le_lem_1802 {x y : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) :
    1 ≤ x / (31 * y⁻¹) ∧ x / (31 * y⁻¹) ≤ x * y := by
  have e : x / (31 * y⁻¹) = x * y / 31 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h2 : 31 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem core_arithmetic_le_lem_350 {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (T ^ k)⁻¹ ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc (10:ℝ) ^ 6 = 100 ^ 3 := by norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk

theorem log_prop_lem_36 {d artinGaloisDef_1328 : ℝ} {c cH : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328)
    (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) :
    CoreArithmeticNs3042 B T (B * T ^ cH + artinGaloisDef_1328 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      1 (2 * cH + c + 20) := by
  have val_fld_6406 : (2:ℝ) ≤ T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ val_fld_5822
  have val_fld_2826 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ val_fld_5822
  have h2 : CoreArithmeticNs3042 B T 2 0 1 := CoreArithmeticNs3042.small (by norm_num) val_fld_6406
  have hP2 := (CoreArithmeticNs3042.polynomial_rings_le_lem_446 (B := B) val_fld_6406 cH).add hB val_fld_6406 h2
  have prop_fld_2202 : CoreArithmeticNs3042 B T artinGaloisDef_1328 0 1 := CoreArithmeticNs3042.small (by linarith) h_card_hyp_30
  have h_step_hyp_24144 := (h2.mul hB val_fld_6406 hP2).matrix_linear_ne_zero_lem_8 hB val_fld_6406 (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 (c + 10))
  have h1 : (1:ℝ) ≤ 2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹ := core_arithmetic_le_lem_2894 (by linarith) val_fld_2826
  exact (((CoreArithmeticNs3042.ArtinGaloisStruct12 hB).mul hB val_fld_6406 (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 cH)).add hB val_fld_6406
    ((prop_fld_2202.mul hB val_fld_6406 hP2).mul hB val_fld_6406 (h_step_hyp_24144.log_eq_lem_2 h1))).mono hB val_fld_6406 (by omega) (by omega)

theorem core_arithmetic_le_lem_5984 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (val_fld_4070 : 0 ≤ N)
    (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧
      3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ := by
  have val_fld_2864 : (0:ℝ) < T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹) := by
    rw [show c + 10 = c + (2 + 8) by omega, pow_add, pow_add, mul_inv, mul_inv]
  have ha0 : 0 ≤ (T ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
  have polynomial_rings_lt_lem_106 : (T ^ c)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hT.trans (le_self_pow₀ val_fld_5822 (by omega)))
  have h_lt_hyp_628 : N * (T ^ 2)⁻¹ ≤ 1 := by
    calc N * (T ^ 2)⁻¹ ≤ T ^ 2 * (T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 (pow_nonneg val_fld_2864.le _))
      _ = 1 := mul_inv_cancel₀ (pow_pos val_fld_2864 2).ne'
  have h_le_hyp_8276 : 0 ≤ N * (T ^ 2)⁻¹ := mul_nonneg val_fld_4070 (inv_nonneg.2 (pow_nonneg val_fld_2864.le _))
  have hq : (T ^ 8)⁻¹ ≤ 1 / 10 ^ 6 := core_arithmetic_le_lem_350 hT (by norm_num)
  have polynomial_rings_eq_lem_1442 : 0 ≤ (T ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
  have mvpoly_poly_tot_deg_le_lem_206 : N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul h_lt_hyp_628 hq polynomial_rings_eq_lem_1442 zero_le_one
  have h_prod_ne_zero_hyp : 0 ≤ N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ := mul_nonneg h_le_hyp_8276 polynomial_rings_eq_lem_1442
  rw [hsplit]
  constructor
  · have e : N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        31 * ((T ^ c)⁻¹ * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    nlinarith [mul_le_mul polynomial_rings_lt_lem_106 mvpoly_poly_tot_deg_le_lem_206 h_prod_ne_zero_hyp (by norm_num : (0:ℝ) ≤ 1 / 100)]
  · have e : 3600 * N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    calc (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) ≤ (T ^ c)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ = (T ^ c)⁻¹ := mul_one _

end ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs2102

namespace ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs1274

open ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs2102

theorem core_arithmetic_le_lem_4320 {T B Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (prop_fld_290 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    (T ^ c)⁻¹ ≤ 1 / T ∧ (T ^ c'')⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 ∧ (B * T ^ c'' / (T ^ c)⁻¹) ^ 20 ≤ Λ ∧
      T ≤ B * T ^ c'' ∧ (T ^ c'')⁻¹ ≤ (T ^ (4 * (c + 10) + 4))⁻¹ := by
  have val_fld_6406 : (2:ℝ) ≤ T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have val_fld_2864 : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by omega))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (pow_pos (mul_pos (pow_pos val_fld_2864 _) val_fld_2864) 4) ?_
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ val_fld_5822 (by omega)
  · have h := (((CoreArithmeticNs3042.ArtinGaloisStruct12 (T := T) hB).mul hB val_fld_6406 (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 c'')).matrix_linear_ne_zero_lem_8 hB val_fld_6406
      (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 c)).pow hB val_fld_6406 20
    exact (h.polynomial_rings_eq_lem_56 hB val_fld_6406 (by omega) (by omega)).trans hΛ
  · exact (CoreArithmeticNs3042.small (B := B) val_fld_2864.le le_rfl).core_arithmetic_le_lem_110 hB val_fld_6406 (by omega) (by omega)
  · exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by omega))

theorem log_le_lem_938 {T B d artinGaloisDef_1328 Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328)
    (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (prop_fld_290 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (T ^ cH + 2) * (B * T ^ cH + artinGaloisDef_1328 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))) /
      (T ^ (c + 10))⁻¹ ^ 3 ≤ Λ := by
  have val_fld_6406 : (2:ℝ) ≤ T := by linarith
  have hI := log_prop_lem_36 (c := c) (cH := cH) hT hB hd hdc h_card_hyp_30
  have hd' : CoreArithmeticNs3042 B T d 0 1 := CoreArithmeticNs3042.small (by linarith) (hdc.trans h_card_hyp_30)
  have h_dvd_hyp_98 : CoreArithmeticNs3042 B T 8 0 1 := CoreArithmeticNs3042.small (by norm_num) (by linarith)
  have h2 : CoreArithmeticNs3042 B T 2 0 1 := CoreArithmeticNs3042.small (by norm_num) val_fld_6406
  have hP2 := (CoreArithmeticNs3042.polynomial_rings_le_lem_446 (B := B) val_fld_6406 cH).add hB val_fld_6406 h2
  have h := (hd'.mul hB val_fld_6406 ((h_dvd_hyp_98.mul hB val_fld_6406 hP2).mul hB val_fld_6406 hI)).core_arithmetic_prop_lem_3788 hB val_fld_6406
    (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 (c + 10)) 3
  exact (h.polynomial_rings_eq_lem_56 hB val_fld_6406 (by omega) (by omega)).trans hΛ

theorem log_le_lem_1094 {T B d artinGaloisDef_1328 Λ : ℝ} {c cH c'' c' deriv_norm_integral_le_lem_2 : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hdn : (deriv_norm_integral_le_lem_2 : ℝ) = d)
    (hd : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (prop_fld_290 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c')
    (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (deriv_norm_integral_le_lem_2 * (T ^ cH + 2)) * (deriv_norm_integral_le_lem_2 : ℝ) ^ 3 * (deriv_norm_integral_le_lem_2 * (B * T ^ cH) + artinGaloisDef_1328 * deriv_norm_integral_le_lem_2 * (deriv_norm_integral_le_lem_2 * (T ^ cH + 2)) *
        Real.log (2 * (deriv_norm_integral_le_lem_2 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹))) / 1 ^ 3 ≤ Λ ∧
      2 * (deriv_norm_integral_le_lem_2 * (T ^ cH + 2)) ≤ B * T ^ c'' ∧
      deriv_norm_integral_le_lem_2 * (B * T ^ cH) + artinGaloisDef_1328 * deriv_norm_integral_le_lem_2 * (deriv_norm_integral_le_lem_2 * (T ^ cH + 2)) * Real.log (2 * (deriv_norm_integral_le_lem_2 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹) ≤
        B * T ^ c'' ∧
      20 * deriv_norm_integral_le_lem_2 * (T ^ (c + 10))⁻¹ ≤ (T ^ c)⁻¹ / T ^ 2 := by
  have val_fld_6406 : (2:ℝ) ≤ T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have val_fld_2864 : (0:ℝ) < T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ val_fld_5822
  have val_fld_2826 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ val_fld_5822
  have h2 : CoreArithmeticNs3042 B T 2 0 1 := CoreArithmeticNs3042.small (by norm_num) val_fld_6406
  have h_dvd_hyp_98 : CoreArithmeticNs3042 B T 8 0 1 := CoreArithmeticNs3042.small (by norm_num) (by linarith)
  have hd' : CoreArithmeticNs3042 B T d 0 1 := CoreArithmeticNs3042.small (by linarith) (hdc.trans h_card_hyp_30)
  have hn : CoreArithmeticNs3042 B T (deriv_norm_integral_le_lem_2 : ℝ) 0 1 := CoreArithmeticNs3042.small (Nat.cast_nonneg _) (by rw [hdn]; linarith)
  have prop_fld_2202 : CoreArithmeticNs3042 B T artinGaloisDef_1328 0 1 := CoreArithmeticNs3042.small (by linarith) h_card_hyp_30
  have hP2 := (CoreArithmeticNs3042.polynomial_rings_le_lem_446 (B := B) val_fld_6406 cH).add hB val_fld_6406 h2
  have h_le_hyp_10786 := hn.mul hB val_fld_6406 hP2
  have h1 : (1:ℝ) ≤ 2 * (deriv_norm_integral_le_lem_2 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹ :=
    core_arithmetic_le_lem_2894 (by rw [hdn]; nlinarith) val_fld_2826
  have matrix_eq_zero_lem_168 := (hn.mul hB val_fld_6406 ((CoreArithmeticNs3042.ArtinGaloisStruct12 hB).mul hB val_fld_6406 (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 cH))).add hB val_fld_6406
    (((prop_fld_2202.mul hB val_fld_6406 hn).mul hB val_fld_6406 h_le_hyp_10786).mul hB val_fld_6406
      (((h2.mul hB val_fld_6406 h_le_hyp_10786).matrix_linear_ne_zero_lem_8 hB val_fld_6406 (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 (c + 10))).log_eq_lem_2 h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, div_one]
    exact ((hd'.mul hB val_fld_6406 (((h_dvd_hyp_98.mul hB val_fld_6406 h_le_hyp_10786).mul hB val_fld_6406 (hn.pow hB val_fld_6406 3)).mul hB val_fld_6406 matrix_eq_zero_lem_168)).polynomial_rings_eq_lem_56
      hB val_fld_6406 (by omega) (by omega)).trans hΛ
  · exact (h2.mul hB val_fld_6406 h_le_hyp_10786).core_arithmetic_le_lem_110 hB val_fld_6406 (by omega) (by omega)
  · exact matrix_eq_zero_lem_168.core_arithmetic_le_lem_110 hB val_fld_6406 (by omega) (by omega)
  · have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)) := by
      rw [show c + 10 = c + (2 + (1 + 7)) by omega, pow_add, pow_add, pow_add, pow_one, mul_inv, mul_inv,
        mul_inv]
    rw [hsplit, div_eq_mul_inv]
    have ha : 0 ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg val_fld_2864.le _)) (inv_nonneg.2 (pow_nonneg val_fld_2864.le _))
    have hdt : (deriv_norm_integral_le_lem_2 : ℝ) * T⁻¹ ≤ 1 := by
      calc (deriv_norm_integral_le_lem_2 : ℝ) * T⁻¹ ≤ T * T⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [hdn]; linarith) (inv_nonneg.2 val_fld_2864.le)
        _ = 1 := mul_inv_cancel₀ val_fld_2864.ne'
    have hq : (T ^ 7)⁻¹ ≤ 1 / 10 ^ 6 := core_arithmetic_le_lem_350 hT (by norm_num)
    have polynomial_rings_eq_lem_1442 : 0 ≤ (T ^ 7)⁻¹ := inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
    have mvpoly_poly_tot_deg_le_lem_206 : (deriv_norm_integral_le_lem_2 : ℝ) * T⁻¹ * (T ^ 7)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hdt hq polynomial_rings_eq_lem_1442 zero_le_one
    calc 20 * (deriv_norm_integral_le_lem_2 : ℝ) * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)))
        = (T ^ c)⁻¹ * (T ^ 2)⁻¹ * (20 * ((deriv_norm_integral_le_lem_2 : ℝ) * T⁻¹ * (T ^ 7)⁻¹)) := by ring
      _ ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (T ^ c)⁻¹ * (T ^ 2)⁻¹ := mul_one _

theorem core_arithmetic_le_lem_5636 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (val_fld_4070 : 0 ≤ N) (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧ 3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ :=
  core_arithmetic_le_lem_5984 hT hc val_fld_4070 hN

theorem log_prop_lem_14 {T B d artinGaloisDef_1328 Λ N : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdc : d ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ T ^ 2) (prop_fld_290 : 2 * cH + 5 * c + 50 ≤ c'')
    (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    ArtinGaloisNs2358.IsLogLePred10 d artinGaloisDef_1328 N (2 * (T ^ cH + 2))
      (B * T ^ cH + artinGaloisDef_1328 * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      (31 * (T ^ (c + 10))⁻¹) (T ^ c)⁻¹ (B * T ^ c'') Λ := by
  have val_fld_6406 : (2:ℝ) ≤ T := by linarith
  have val_fld_5822 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ val_fld_5822
  have hE : (31:ℝ) ≤ T ^ (c + 10) := by
    have : T ≤ T ^ (c + 10) := le_self_pow₀ val_fld_5822 (by omega)
    linarith
  have hI := log_prop_lem_36 (c := c) (cH := cH) hT hB hd hdc h_card_hyp_30
  have h2 : CoreArithmeticNs3042 B T 2 0 1 := CoreArithmeticNs3042.small (by norm_num) val_fld_6406
  have h4 : CoreArithmeticNs3042 B T 4 0 1 := CoreArithmeticNs3042.small (by norm_num) (by linarith)
  have h_dvd_hyp_98 : CoreArithmeticNs3042 B T 8 0 1 := CoreArithmeticNs3042.small (by norm_num) (by linarith)
  have hd' : CoreArithmeticNs3042 B T d 0 1 := CoreArithmeticNs3042.small (by linarith) (hdc.trans h_card_hyp_30)
  have prop_fld_2202 : CoreArithmeticNs3042 B T artinGaloisDef_1328 0 1 := CoreArithmeticNs3042.small (by linarith) h_card_hyp_30
  have hN' : CoreArithmeticNs3042 B T N 0 2 := (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 2).core_arithmetic_le_lem_78 (by linarith) hN
  have hP2 := (CoreArithmeticNs3042.polynomial_rings_le_lem_446 (B := B) val_fld_6406 cH).add hB val_fld_6406 h2
  have hA := hN'.mul hB val_fld_6406 ((h2.mul hB val_fld_6406 hP2).add hB val_fld_6406 h2)
  have hA1 : (1:ℝ) ≤ N * (2 * (T ^ cH + 2) + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have polynomial_rings_eq_lem_774 := core_arithmetic_le_lem_3392 (x := 2 * (N * (2 * (T ^ cH + 2) + 2))) (by linarith) hE hN1
  have val_fld_5668 := (((h2.mul hB val_fld_6406 hA).mul hB val_fld_6406 (hN'.mul hB val_fld_6406 (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 (c + 10)))).core_arithmetic_le_lem_78
    (by linarith [polynomial_rings_eq_lem_774.1]) polynomial_rings_eq_lem_774.2).log_eq_lem_2 polynomial_rings_eq_lem_774.1
  have matrix_eq_zero_lem_168 := (hN'.mul hB val_fld_6406 hI).add hB val_fld_6406 (((prop_fld_2202.mul hB val_fld_6406 hN').mul hB val_fld_6406 hA).mul hB val_fld_6406 val_fld_5668)
  have hA2 := hN'.mul hB val_fld_6406 ((h2.mul hB val_fld_6406 hA).add hB val_fld_6406 h2)
  have h_le_hyp_15022 : (1:ℝ) ≤ N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2) :=
    one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have norm_le_lem_540 := core_arithmetic_le_lem_1802 (x := 2 * (N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2))) (by linarith) hE
  have hL2 := (((h2.mul hB val_fld_6406 hA2).mul hB val_fld_6406 (CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 (c + 10))).core_arithmetic_le_lem_78
    (by linarith [norm_le_lem_540.1]) norm_le_lem_540.2).log_eq_lem_2 norm_le_lem_540.1
  have hK := (hN'.mul hB val_fld_6406 matrix_eq_zero_lem_168).add hB val_fld_6406 (((prop_fld_2202.mul hB val_fld_6406 hN').mul hB val_fld_6406 hA2).mul hB val_fld_6406 hL2)
  unfold ArtinGaloisNs2358.IsLogLePred10
  refine ⟨matrix_eq_zero_lem_168.1, ?_, ?_, ?_, ?_⟩
  · exact ((hd'.mul hB val_fld_6406 (((h_dvd_hyp_98.mul hB val_fld_6406 hA).mul hB val_fld_6406 (hN'.pow hB val_fld_6406 3)).mul hB val_fld_6406 matrix_eq_zero_lem_168)).core_arithmetic_prop_lem_1062
      hB val_fld_6406 ((CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 c).mul hB val_fld_6406 (h4.mul hB val_fld_6406 hN')) 3).polynomial_rings_eq_lem_56 hB val_fld_6406 (by omega) (by omega)
      |>.trans hΛ
  · exact ((hd'.mul hB val_fld_6406 (((h_dvd_hyp_98.mul hB val_fld_6406 hA2).mul hB val_fld_6406 (hN'.pow hB val_fld_6406 3)).mul hB val_fld_6406 hK)).core_arithmetic_prop_lem_1062
      hB val_fld_6406 ((CoreArithmeticNs3042.polynomial_rings_le_lem_446 val_fld_6406 c).mul hB val_fld_6406 h4) 3).polynomial_rings_eq_lem_56 hB val_fld_6406 (by omega) (by omega) |>.trans hΛ
  · exact (h2.mul hB val_fld_6406 hA2).core_arithmetic_le_lem_110 hB val_fld_6406 (by omega) (by omega)
  · exact hK.core_arithmetic_le_lem_110 hB val_fld_6406 (by omega) (by omega)

end ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs1274
