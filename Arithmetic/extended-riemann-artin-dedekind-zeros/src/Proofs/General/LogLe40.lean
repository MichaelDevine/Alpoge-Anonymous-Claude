module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs404.AuxNs6828

theorem log_le_lem_606 {T aux_sym_9065 R nb δ S : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ aux_sym_9065) (h_step_14040 : aux_sym_9065 ^ 10 ≤ T)
    (hR : 1 ≤ R) (hnb : 1 ≤ nb) (h_step_11732 : nb * R ≤ T) (hδ : δ = 1 / T ^ 2)
    (hS : S = nb * (aux_sym_9065 * R + 2 * δ)) :
    nb * (aux_sym_9065 * R * Real.log (2 * R / δ)) + nb * (aux_sym_9065 * S * Real.log (2 * S / δ)) ≤ aux_sym_9065 * T ^ 3 := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_6035 : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 ≤ aux_sym_9065 := by linarith
  have h_step_53090 : 0 ≤ nb := by linarith
  have h_step_19476 : nb ≤ T := by nlinarith
  have h_step_49159 : aux_sym_9065 ≤ T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_14040
  have h_step_50908 : δ * T ^ 2 = 1 := by rw [hδ]; field_simp
  have h_step_17860 : nb * δ ≤ 1 := by
    have : nb * δ ≤ T * δ := mul_le_mul_of_nonneg_right h_step_19476 aux_sym_6035.le
    have h2 : T * δ ≤ 1 := by nlinarith
    linarith
  have hRS : R ≤ S := by
    rw [hS]
    have h1 : R ≤ aux_sym_9065 * R := by nlinarith
    have h2 : aux_sym_9065 * R ≤ nb * (aux_sym_9065 * R) := by nlinarith
    nlinarith
  have hS2 : S ≤ 2 * aux_sym_9065 * T := by
    rw [hS]
    have h1 : nb * (aux_sym_9065 * R) ≤ aux_sym_9065 * T := by nlinarith
    nlinarith
  have hS0 : 0 < S := by linarith
  have h_step_7402 : 1 ≤ 2 * R / δ := by
    rw [le_div_iff₀ aux_sym_6035]
    have : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; nlinarith
    linarith
  have h_step_33487 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) aux_sym_6035.le)
  have h_step_6513 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg h_step_7402
  have h_step_14704 : 0 ≤ Real.log (2 * S / δ) := le_trans h_step_6513 h_step_33487
  have hx : 2 * S / δ ≤ T ^ 5 := by
    rw [div_le_iff₀ aux_sym_6035]
    have h4 : 4 * aux_sym_9065 ≤ T ^ 2 := by nlinarith
    have e : T ^ 5 * δ = T ^ 3 := by
      have : T ^ 5 * δ = T ^ 3 * (δ * T ^ 2) := by ring
      rw [this, h_step_50908, mul_one]
    rw [e]
    nlinarith
  have h_step_29234 : Real.log (2 * S / δ) ≤ 5 * Real.log T := by
    have e : 5 * Real.log T = Real.log (T ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) hx
  have h_step_27875 : 0 < √T := Real.sqrt_pos.mpr aux_sym_4786
  have h_step_8625 : Real.log T ≤ 2 * √T := by
    have e : Real.log T = 2 * Real.log √T := by
      rw [Real.log_sqrt aux_sym_4786.le]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos h_step_27875
    linarith
  have h_step_31637 : 40 * aux_sym_9065 ≤ √T := by
    rw [Real.le_sqrt (by positivity) aux_sym_4786.le]
    have h_step_21241 : (1600 : ℝ) ≤ aux_sym_9065 ^ 8 := by
      have : (100 : ℝ) ^ 8 ≤ aux_sym_9065 ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
      nlinarith
    have e : aux_sym_9065 ^ 10 = aux_sym_9065 ^ 2 * aux_sym_9065 ^ 8 := by ring
    nlinarith [sq_nonneg aux_sym_9065]
  have aux_sym_6765 : Real.log (2 * S / δ) ≤ 10 * √T := by linarith
  have hA : nb * (aux_sym_9065 * R * Real.log (2 * R / δ)) ≤ nb * (aux_sym_9065 * S * Real.log (2 * S / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hRS hc0) h_step_33487 h_step_6513
      (by positivity)) h_step_53090
  have hB : nb * (aux_sym_9065 * S * Real.log (2 * S / δ)) ≤ T * (aux_sym_9065 * (2 * aux_sym_9065 * T) * (10 * √T)) :=
    mul_le_mul h_step_19476 (mul_le_mul (mul_le_mul_of_nonneg_left hS2 hc0) aux_sym_6765 h_step_14704 (by positivity))
      (by positivity) aux_sym_4786.le
  have h_step_2798 : √T * √T = T := Real.mul_self_sqrt aux_sym_4786.le
  have hC : 2 * (T * (aux_sym_9065 * (2 * aux_sym_9065 * T) * (10 * √T))) ≤ aux_sym_9065 * T ^ 3 := by
    have e : 2 * (T * (aux_sym_9065 * (2 * aux_sym_9065 * T) * (10 * √T))) = aux_sym_9065 * T ^ 2 * ((40 * aux_sym_9065) * √T) := by ring
    rw [e]
    have h1 : (40 * aux_sym_9065) * √T ≤ √T * √T := mul_le_mul_of_nonneg_right h_step_31637 h_step_27875.le
    rw [h_step_2798] at h1
    have : aux_sym_9065 * T ^ 2 * ((40 * aux_sym_9065) * √T) ≤ aux_sym_9065 * T ^ 2 * T :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  linarith

theorem aux_le_lem_6833 {T aux_sym_9065 ε K nb δ aux_sym_7370 : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ aux_sym_9065) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (h_step_53090 : 0 ≤ nb) (h_step_19476 : nb ≤ T) (hδ : δ = 1 / T ^ 2) (h_step_14798 : 0 ≤ aux_sym_7370)
    (hS2 : aux_sym_7370 ≤ 2 * (aux_sym_9065 + 1) ^ 2 * ε ^ 2 * K + 2 * nb * δ ^ 2) :
    √aux_sym_7370 + nb * δ + 4 * nb * δ ≤ 4 * aux_sym_9065 * (ε + 1 / T) * √K := by
  have aux_sym_4786 : 0 < T := by linarith
  set t : ℝ := 1 / T with ht
  have aux_sym_9449 : 0 < t := by positivity
  have aux_sym_799 : t ≤ 1 / 100 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hT
  have h_step_29547 : δ = t ^ 2 := by rw [hδ, ht]; ring
  have h_step_20172 : nb * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one aux_sym_4786]; exact h_step_19476
  have hsK : 1 ≤ √K := by rw [Real.one_le_sqrt]; exact hK
  have h_step_20922 : √K ^ 2 = K := Real.sq_sqrt (by linarith)
  have h_step_17860 : nb * δ ≤ t := by
    rw [h_step_29547]
    have : nb * t ^ 2 = (nb * t) * t := by ring
    rw [this]
    nlinarith
  have h_step_54522 : 2 * nb * δ ^ 2 ≤ 4 * t ^ 2 := by
    rw [h_step_29547]
    have e : 2 * nb * (t ^ 2) ^ 2 = 2 * (nb * t) * t ^ 3 := by ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    nlinarith [pow_pos aux_sym_9449 3]
  have hsq : √aux_sym_7370 ≤ 2 * aux_sym_9065 * ε * √K + 2 * t := by
    have h_step_9040 : aux_sym_7370 ≤ (2 * aux_sym_9065 * ε * √K + 2 * t) ^ 2 := by
      have e : (2 * aux_sym_9065 * ε * √K + 2 * t) ^ 2 =
          4 * aux_sym_9065 ^ 2 * ε ^ 2 * √K ^ 2 + 8 * aux_sym_9065 * ε * √K * t + 4 * t ^ 2 := by ring
      rw [h_step_20922] at e
      rw [e]
      have h1 : 2 * (aux_sym_9065 + 1) ^ 2 * ε ^ 2 * K ≤ 4 * aux_sym_9065 ^ 2 * ε ^ 2 * K := by
        have : 2 * (aux_sym_9065 + 1) ^ 2 ≤ 4 * aux_sym_9065 ^ 2 := by nlinarith
        have h0 : 0 ≤ ε ^ 2 * K := by positivity
        nlinarith
      have h2 : 0 ≤ 8 * aux_sym_9065 * ε * √K * t := by positivity
      linarith
    calc √aux_sym_7370 ≤ √((2 * aux_sym_9065 * ε * √K + 2 * t) ^ 2) := Real.sqrt_le_sqrt h_step_9040
      _ = 2 * aux_sym_9065 * ε * √K + 2 * t := Real.sqrt_sq (by positivity)
  have hfin : 2 * aux_sym_9065 * ε * √K + 7 * t ≤ 4 * aux_sym_9065 * (ε + t) * √K := by
    have e : 4 * aux_sym_9065 * (ε + t) * √K = 4 * aux_sym_9065 * ε * √K + 4 * aux_sym_9065 * √K * t := by ring
    rw [e]
    have h1 : 0 ≤ 2 * aux_sym_9065 * ε * √K := by positivity
    have h2 : 7 * t ≤ 4 * aux_sym_9065 * √K * t := by
      have : (7 : ℝ) ≤ 4 * aux_sym_9065 * √K := by nlinarith
      nlinarith
    linarith
  linarith

end aux_sym_10207.AuxNs404.AuxNs6828
