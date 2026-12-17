module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Metric.ZmodDistLog13
public import Proofs.Measure.MeasurableMeasureExp17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
namespace AuxNs5429
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem aux_le_lem_5500 {G x aux_sym_998 R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (h_step_17829 : T ≤ x) (hG : T ≤ G)
    (h_step_5902 : aux_sym_998 ≤ x ^ 2) (hR : R ≤ 3 * x ^ 6) :
    (aux_sym_998 * G + R) + (aux_sym_998 * G + x ^ c') + T ^ 2 + 100 ≤ 8 * G * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have hy2 : x ^ 2 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have h_step_47912 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  have aux_sym_10464 : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h_step_17829 2
  have hy0 : 0 ≤ x ^ (c' + 6) := by positivity
  have h_step_55440 : x ^ (c' + 6) ≤ G * x ^ (c' + 6) := le_mul_of_one_le_left hy0 aux_sym_4939
  have h_step_28155 : aux_sym_998 * G ≤ x ^ (c' + 6) * G := mul_le_mul_of_nonneg_right (h_step_5902.trans hy2) (by linarith)
  nlinarith

theorem aux_le_lem_7240 {x Q R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (h_step_17829 : T ≤ x) (hQ : Q ≤ x ^ 6)
    (hR : R ≤ 3 * x ^ 6) : (Q + 1 + R) + x ^ c' + T + 100 ≤ 8 * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have h_step_47912 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  linarith

theorem aux_le_lem_3972 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) : (k : ℝ) + 2 ≤ T ^ 62 := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_19826 : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ aux_sym_9572 (show 1 ≤ 61 by norm_num)
  calc (k : ℝ) + 2 ≤ 2 * T ^ 61 := by linarith
    _ ≤ T * T ^ 61 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ 62 := by ring

theorem aux_le_lem_9796 {T Λ : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) (hΛ : T ^ 190 ≤ Λ) :
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 50 := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_2800 := aux_le_lem_3972 hT hk
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ 1 / 100 := by
    have h_step_35698 : 100 ≤ T ^ 128 := hT.trans (by simpa using pow_le_pow_right₀ aux_sym_9572 (show 1 ≤ 128 by norm_num))
    calc ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ T ^ 62 * (T ^ 190)⁻¹ :=
          mul_le_mul_of_nonneg_right h_step_2800 (by positivity)
      _ = (T ^ 128)⁻¹ := by field_simp
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_35698
  have h2 : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have aux_sym_6640 : (k : ℝ) + 1 ≤ T ^ 62 := by linarith
    have aux_sym_10464 : T ^ 2 + 1 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1)) ≤ 8 * T ^ 188 := by
      calc ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1))
          ≤ T ^ 62 * (4 * (T ^ 62) ^ 2 * (2 * T ^ 2)) := by gcongr
        _ = 8 * T ^ 188 := by ring
    have h_step_21215 : 800 * T ^ 188 ≤ T ^ 190 := by
      have : (800 : ℝ) ≤ T ^ 2 := by nlinarith
      calc 800 * T ^ 188 ≤ T ^ 2 * T ^ 188 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 190 := by ring
    rw [← mul_div_assoc, div_le_iff₀ h_step_24673]
    linarith
  calc ((k : ℝ) + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ)
      = ((k : ℝ) + 2) * (T ^ 190)⁻¹ + ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) := by ring
    _ ≤ 1 / 50 := by linarith

theorem aux_le_lem_10639 {T β G e Λ aux_sym_998 : ℝ} {c' c k R₀ : ℕ} (hT : 100 ≤ T) (hc : 100 * c' + 100000 ≤ c) (h_step_14888 : 1 ≤ c')
    (hβ : T ^ c ≤ β) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (h_step_13020 : T ≤ G) (h_step_52205 : (G / e) ^ 20 ≤ Λ) (h_step_31285 : (β * T) ^ c ≤ Λ)
    (h_step_47831 : 0 ≤ aux_sym_998) (h_step_5902 : aux_sym_998 ≤ β * T ^ 2) (hk : (k : ℝ) ≤ T ^ 61) (hR₀ : (R₀ : ℝ) ≤ 3 * β * T ^ 6) :
    ((k + 2) * ((aux_sym_998 * G + R₀) + (aux_sym_998 * G + (β * T) ^ c') + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    ((k + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80 ≤ Λ ∧
    1 / 10 + (k + 1) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_13241 : 1 ≤ T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_10953 : 1 ≤ β := h_step_13241.trans hβ
  have h_step_17829 : T ≤ β * T := le_mul_of_one_le_left (by linarith) h_step_10953
  have hx1 : 1 ≤ β * T := by linarith
  have h_step_4090 : (β * T) ^ 190 ≤ Λ := (pow_le_pow_right₀ hx1 (by omega)).trans h_step_31285
  have h_step_34305 : T ^ 190 ≤ Λ := (pow_le_pow_left₀ (by linarith) h_step_17829 190).trans h_step_4090
  have h_step_24673 : 0 ≤ Λ := le_trans (by positivity) h_step_34305
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ h_step_13241)
  have h_step_41509 : 0 ≤ G := by linarith
  have h_step_23409 : G ≤ G / e := le_div_self h_step_41509 he0 he1
  have h_step_2800 := aux_le_lem_3972 hT hk
  have h_step_7498 : (k : ℝ) + 2 ≤ (β * T) ^ 62 := h_step_2800.trans (pow_le_pow_left₀ (by linarith) h_step_17829 62)
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_6493 : β ≤ β ^ 2 := by nlinarith
  have h_step_55759 : β ≤ β ^ 6 := by simpa using pow_le_pow_right₀ h_step_10953 (show 1 ≤ 6 by norm_num)
  have h_step_28191 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ h_step_10953 (by norm_num)
  have aux_sym_10464 : (0 : ℝ) ≤ T ^ 2 := by positivity
  have aux_sym_2979 : (0 : ℝ) ≤ T ^ 6 := by positivity
  have h_step_12196 : aux_sym_998 ≤ (β * T) ^ 2 := by
    rw [mul_pow]; exact h_step_5902.trans (mul_le_mul_of_nonneg_right h_step_6493 aux_sym_10464)
  have h_step_33415 : (R₀ : ℝ) ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right h_step_55759 aux_sym_2979]
  have hQx : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this, mul_pow]; exact mul_le_mul_of_nonneg_right h_step_28191 aux_sym_2979
  have h_step_23563 : (8 : ℝ) ≤ β * T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS := aux_le_lem_5500 (c' := c') hT h_step_17829 h_step_13020 h_step_12196 h_step_33415
    have h_step_37854 : 0 ≤ ((k : ℝ) + 2) * ((aux_sym_998 * G + R₀) + (aux_sym_998 * G + (β * T) ^ c') + T ^ 2 + 100) := by positivity
    have hA : ((k : ℝ) + 2) * ((aux_sym_998 * G + R₀) + (aux_sym_998 * G + (β * T) ^ c') + T ^ 2 + 100) ≤
        G * (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * ((aux_sym_998 * G + R₀) + (aux_sym_998 * G + (β * T) ^ c') + T ^ 2 + 100)
          ≤ (β * T) ^ 62 * (8 * G * (β * T) ^ (c' + 6)) := by gcongr
        _ = G * (8 * (β * T) ^ (c' + 68)) := by ring
        _ ≤ G * ((β * T) * (β * T) ^ (c' + 68)) := by gcongr
        _ = G * (β * T) ^ (c' + 69) := by ring
    have h_step_4266 := pow_le_pow_left₀ h_step_37854 hA 10
    have hsq : ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 = G ^ 20 * (β * T) ^ (20 * (c' + 69)) := by ring
        _ ≤ (G / e) ^ 20 * (β * T) ^ c :=
          mul_le_mul (pow_le_pow_left₀ h_step_41509 h_step_23409 20) (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (by positivity)
        _ ≤ Λ * Λ := mul_le_mul h_step_52205 h_step_31285 (by positivity) h_step_24673
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_step_24673 ((pow_le_pow_left₀ (by positivity) h_step_4266 2).trans hsq)
  · have hS := aux_le_lem_7240 (c' := c') hT h_step_17829 hQx h_step_33415
    have hB0 : 0 ≤ ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) := by positivity
    have hB : ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
        (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)
          ≤ (β * T) ^ 62 * (8 * (β * T) ^ (c' + 6)) := by gcongr
        _ = 8 * (β * T) ^ (c' + 68) := by ring
        _ ≤ (β * T) * (β * T) ^ (c' + 68) := by gcongr
        _ = (β * T) ^ (c' + 69) := by ring
    calc (((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80
        ≤ ((β * T) ^ (c' + 69)) ^ 80 := pow_le_pow_left₀ hB0 hB 80
      _ = (β * T) ^ (80 * (c' + 69)) := by ring
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := h_step_31285
  · have h := aux_le_lem_9796 hT hk h_step_34305
    have hε0 : 0 ≤ (T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ := by positivity
    nlinarith
  · have h := aux_le_lem_9796 hT hk h_step_34305
    linarith


theorem sqrt_eq_lem_6 {T : ℝ} (hT : 0 < T) (n : ℕ) : Real.sqrt ((T ^ (2 * n))⁻¹) = (T ^ n)⁻¹ := by
  rw [pow_mul', ← inv_pow, Real.sqrt_sq (by positivity)]

theorem aux_le_lem_18 {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) : (T ^ n)⁻¹ ≤ (T ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hT hmn)

theorem aux_le_lem_1023 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 600)⁻¹) :
    aux_sym_2300 x (3 * T ^ 2) ≤ (T ^ 122)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hx1 : x < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hsq : Real.sqrt x ≤ (T ^ 300)⁻¹ := by
    rw [← sqrt_eq_lem_6 aux_sym_4786 300]
    exact Real.sqrt_le_sqrt hx
  have hH := MeasurableMeasureNs49.sqrt_le_lem_9 hx0 hx1
  have h1 : x * (3 * T ^ 2) ≤ 3 * (T ^ 598)⁻¹ := by
    calc x * (3 * T ^ 2) ≤ (T ^ 600)⁻¹ * (3 * T ^ 2) := by gcongr
      _ = 3 * (T ^ 598)⁻¹ := by field_simp
  have h_step_38250 : (T ^ 600)⁻¹ ≤ (T ^ 300)⁻¹ := aux_le_lem_18 aux_sym_9572 (by norm_num)
  have h_step_14689 : (T ^ 598)⁻¹ ≤ (T ^ 300)⁻¹ := aux_le_lem_18 aux_sym_9572 (by norm_num)
  have h_step_1006 : 6 * (T ^ 300)⁻¹ ≤ (T ^ 244)⁻¹ := by
    have h_step_12217 : (6 : ℝ) ≤ T ^ 56 := by
      have : (100 : ℝ) ≤ T ^ 56 := le_trans hT (by simpa using pow_le_pow_right₀ aux_sym_9572 (by norm_num : 1 ≤ 56))
      linarith
    have : T ^ 300 = T ^ 244 * T ^ 56 := by ring
    rw [this, mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    · calc 6 * (T ^ 244)⁻¹ ≤ T ^ 56 * (T ^ 244)⁻¹ := by gcongr
        _ = (T ^ 244)⁻¹ * T ^ 56 := by ring
  have hS : Real.binEntropy x + x * (3 * T ^ 2) ≤ (T ^ 244)⁻¹ := by linarith
  unfold aux_sym_2300
  rw [← sqrt_eq_lem_6 aux_sym_4786 122]
  exact Real.sqrt_le_sqrt hS

theorem aux_le_lem_3189 {T c : ℝ} (hT : 0 < T) {m n : ℕ} (hc : c ≤ T ^ n) :
    c * (T ^ (m + n))⁻¹ ≤ (T ^ m)⁻¹ := by
  have h1 : c * (T ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
  rw [pow_add, mul_inv]
  calc c * ((T ^ m)⁻¹ * (T ^ n)⁻¹) = (T ^ m)⁻¹ * (c * (T ^ n)⁻¹) := by ring
    _ ≤ (T ^ m)⁻¹ * 1 := by gcongr
    _ = (T ^ m)⁻¹ := mul_one _

theorem aux_le_lem_5976 {T c : ℝ} (hT : 0 ≤ T) {m n : ℕ} (hc : c ≤ T ^ n) : c * T ^ m ≤ T ^ (n + m) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem aux_le_lem_2837 {T c : ℝ} (hT : 100 ≤ T) {n m : ℕ} (hc : c ≤ 100 ^ n) (hnm : n ≤ m) : c ≤ T ^ m :=
  (hc.trans (pow_le_pow_left₀ (by norm_num) hT n)).trans (pow_le_pow_right₀ (by linarith) hnm)

theorem card_le_lem_380 {T β h_step_25573 : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (h_step_35801 : 0 ≤ h_step_25573) (aux_sym_8195 : h_step_25573 ≤ (T ^ 900)⁻¹) :
    aux_sym_6032 (β * T ^ 2) T h_step_25573 (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * h_step_25573 ≤ 1 / 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_10953 : 1 ≤ β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have h_step_45916 : 0 < β := by linarith
  have hx0 : 0 ≤ 8 * (card : ℝ) * h_step_25573 := by positivity
  have h_step_23563 : 8 * (card : ℝ) * h_step_25573 ≤ 8 * (T ^ 899)⁻¹ := by
    calc 8 * (card : ℝ) * h_step_25573 ≤ 8 * T * (T ^ 900)⁻¹ := by gcongr
      _ = 8 * (T ^ 899)⁻¹ := by
        rw [show T ^ 900 = T * T ^ 899 by ring, mul_inv];      field_simp
  have h_step_21241 : 8 * (T ^ 899)⁻¹ ≤ (T ^ 600)⁻¹ :=
    aux_le_lem_3189 (m := 600) (n := 299) aux_sym_4786 (aux_le_lem_2837 (n := 1) hT (by norm_num) (by norm_num))
  have hx : 8 * (card : ℝ) * h_step_25573 ≤ (T ^ 600)⁻¹ := h_step_23563.trans h_step_21241
  refine ⟨?_, ?_⟩
  · have hF := aux_le_lem_1023 hT hx0 hx
    have aux_sym_6142 : (0 : ℝ) ≤ k := by positivity
    have aux_sym_969 : (k : ℝ) ^ 2 ≤ T ^ 122 := by
      calc (k : ℝ) ^ 2 ≤ (T ^ 61) ^ 2 := by gcongr
        _ = T ^ 122 := by ring
    have h_step_10240 : (k : ℝ) ^ 2 * aux_sym_2300 (8 * (card : ℝ) * h_step_25573) (3 * T ^ 2) ≤ 1 := by
      calc (k : ℝ) ^ 2 * aux_sym_2300 (8 * (card : ℝ) * h_step_25573) (3 * T ^ 2) ≤ T ^ 122 * (T ^ 122)⁻¹ := by
            gcongr; exact Real.sqrt_nonneg _
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hb2 : 0 ≤ β ^ 2 := by positivity
    have t1 : 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * aux_sym_2300 (8 * (card : ℝ) * h_step_25573) (3 * T ^ 2)) ≤
        β ^ 2 * T ^ 29 := by
      have hc : (2 * 10 ^ 4 : ℝ) * T ^ 8 ≤ T ^ 29 :=
        aux_le_lem_5976 (m := 8) (n := 21) aux_sym_4786.le (aux_le_lem_2837 (n := 3) hT (by norm_num) (by norm_num))
      calc 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * aux_sym_2300 (8 * (card : ℝ) * h_step_25573) (3 * T ^ 2))
          ≤ 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * 2 := by gcongr; linarith
        _ = β ^ 2 * ((2 * 10 ^ 4) * T ^ 8) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have h_step_54502 : 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T ≤ β ^ 2 * T ^ 29 := by
      have hc : 100 * T ^ 125 ≤ T ^ 190 := aux_le_lem_5976 (m := 125) (n := 65) aux_sym_4786.le (aux_le_lem_2837 (n := 1) hT (by norm_num) (by norm_num))
      have hc' : 100 * T ^ 125 * (T ^ 190)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
      have h_step_47760 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ aux_sym_9572
      calc 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T
          = β ^ 2 * (100 * (k : ℝ) ^ 2 * T ^ 3 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * (100 * T ^ 122 * T ^ 3 * (T ^ 190)⁻¹) := by gcongr
        _ = β ^ 2 * (100 * T ^ 125 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr; linarith
    have h_step_19065 : 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ β ^ 2 * T ^ 29 := by
      have hc : 300 * T ^ 96 ≤ T ^ 98 := aux_le_lem_5976 (m := 96) (n := 2) aux_sym_4786.le (aux_le_lem_2837 (n := 2) hT (by norm_num) (by norm_num))
      have h_step_55089 : T ^ 98 ≤ β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) hβ
      have aux_sym_514 : 300 * T ^ 125 ≤ β * T ^ 29 := by
        calc 300 * T ^ 125 = (300 * T ^ 96) * T ^ 29 := by ring
          _ ≤ β * T ^ 29 := by gcongr; linarith
      calc 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ 300 * T ^ 122 * β * T ^ 3 := by gcongr
        _ = β * (300 * T ^ 125) := by ring
        _ ≤ β * (β * T ^ 29) := by gcongr
        _ = β ^ 2 * T ^ 29 := by ring
    have aux_sym_9222 : 10 * (β * T ^ 2) ^ 2 * T ≤ β ^ 2 * T ^ 29 := by
      have hc : (10 : ℝ) * T ^ 5 ≤ T ^ 29 := aux_le_lem_5976 (m := 5) (n := 24) aux_sym_4786.le (aux_le_lem_2837 (n := 1) hT (by norm_num) (by norm_num))
      calc 10 * (β * T ^ 2) ^ 2 * T = β ^ 2 * (10 * T ^ 5) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have aux_sym_8421 : (1 : ℝ) ≤ β ^ 2 * T ^ 29 := by
      have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ h_step_10953
      have h_step_47760 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ aux_sym_9572
      nlinarith
    have aux_sym_9739 : 5 * (β ^ 2 * T ^ 29) ≤ β ^ 2 * T ^ 30 := by
      have hc : (5 : ℝ) * T ^ 29 ≤ T ^ 30 := aux_le_lem_5976 (m := 29) (n := 1) aux_sym_4786.le (by simp; linarith)
      calc 5 * (β ^ 2 * T ^ 29) = β ^ 2 * (5 * T ^ 29) := by ring
        _ ≤ β ^ 2 * T ^ 30 := by gcongr
    have key : aux_sym_6032 (β * T ^ 2) T h_step_25573 (β * (T ^ 190)⁻¹) card k =
        10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * aux_sym_2300 (8 * (card : ℝ) * h_step_25573) (3 * T ^ 2)) +
        100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T + 300 * (k : ℝ) ^ 2 * β * T ^ 3 +
        10 * (β * T ^ 2) ^ 2 * T + 1 := by
      unfold aux_sym_6032 cardDef_67; ring
    rw [key]; linarith
  · have h1 : (T ^ 600)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact aux_le_lem_2837 (n := 1) hT (by norm_num) (by norm_num)
    linarith

theorem aux_le_lem_1748 {T e τ aux_sym_4014 aux_sym_9563 k q : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 100000 ≤ c) (he0 : 0 < e)
    (he : e ≤ (T ^ c)⁻¹) (hτ : τ ≤ (e / T) ^ 4) (aux_sym_6142 : 0 ≤ k) (hk : k ≤ T ^ 61) (aux_sym_2439 : 0 ≤ q) (hq : q ≤ T)
    (hQb : 0 < aux_sym_4014) (h_step_17581 : aux_sym_4014 * T ^ c ≤ aux_sym_9563) : τ / 4 + (k + 2 + q) * aux_sym_4014 / aux_sym_9563 ≤ (T ^ 900)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_13241 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  have h_step_39800 : (T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have he1 : e ≤ 1 := he.trans h_step_39800
  have h_step_14050 : e / T ≤ e := div_le_self he0.le aux_sym_9572
  have h_step_52904 : 0 ≤ e / T := by positivity
  have h_step_1097 : τ ≤ e := by
    calc τ ≤ (e / T) ^ 4 := hτ
      _ ≤ (e / T) ^ 1 := pow_le_pow_of_le_one h_step_52904 (h_step_14050.trans he1) (by norm_num)
      _ = e / T := pow_one _
      _ ≤ e := h_step_14050
  have hP : 0 < T ^ c := by positivity
  have aux_sym_6804 : 0 < aux_sym_9563 := lt_of_lt_of_le (by positivity) h_step_17581
  have h2 : (k + 2 + q) * aux_sym_4014 / aux_sym_9563 ≤ (k + 2 + q) * (T ^ c)⁻¹ := by
    rw [div_le_iff₀ aux_sym_6804]
    calc (k + 2 + q) * aux_sym_4014 = (k + 2 + q) * (T ^ c)⁻¹ * (aux_sym_4014 * T ^ c) := by field_simp
      _ ≤ (k + 2 + q) * (T ^ c)⁻¹ * aux_sym_9563 := by gcongr
  have aux_sym_9068 : k + 2 + q ≤ 3 * T ^ 61 := by
    have : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ aux_sym_9572 (by norm_num : 1 ≤ 61)
    linarith
  have h4 : 4 * T ^ 61 ≤ T ^ 100 := by
    have := aux_le_lem_5976 (m := 61) (n := 39) aux_sym_4786.le (aux_le_lem_2837 (c := 4) (n := 1) hT (by norm_num) (by norm_num))
    simpa using this
  have h_step_47979 : (T ^ 1000)⁻¹ = (T ^ 900)⁻¹ * (T ^ 100)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hfin : 4 * T ^ 61 * (T ^ 1000)⁻¹ ≤ (T ^ 900)⁻¹ := by
    rw [h_step_47979]
    calc 4 * T ^ 61 * ((T ^ 900)⁻¹ * (T ^ 100)⁻¹) = (T ^ 900)⁻¹ * (4 * T ^ 61 * (T ^ 100)⁻¹) := by ring
      _ ≤ (T ^ 900)⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h4
      _ = (T ^ 900)⁻¹ := mul_one _
  have h_step_5093 : 1 ≤ T ^ 61 := one_le_pow₀ aux_sym_9572
  have hI : 0 ≤ (T ^ 1000)⁻¹ := by positivity
  calc τ / 4 + (k + 2 + q) * aux_sym_4014 / aux_sym_9563 ≤ (T ^ 1000)⁻¹ + 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
        have a1 : τ / 4 ≤ (T ^ 1000)⁻¹ := by linarith [h_step_1097.trans (he.trans h_step_13241)]
        have a2 : (k + 2 + q) * (T ^ c)⁻¹ ≤ 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
          gcongr
        linarith
    _ ≤ 4 * T ^ 61 * (T ^ 1000)⁻¹ := by nlinarith
    _ ≤ (T ^ 900)⁻¹ := hfin

end AuxNs5429
end aux_sym_9833
