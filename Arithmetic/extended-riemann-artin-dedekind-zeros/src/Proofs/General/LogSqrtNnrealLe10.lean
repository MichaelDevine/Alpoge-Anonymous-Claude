module
public import Proofs.Metric.DistLogNnreal8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430.LogSqrtNs3

open aux_sym_9833

private lemma aux_le_lem_3857 {X : ℝ} (h1 : X < 1) : Real.negMulLog (1 - X) ≤ X := by
  unfold Real.negMulLog
  have h1x : 0 < 1 - X := by linarith
  have aux_sym_7560 : Real.log (1 - X)⁻¹ ≤ (1 - X)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
  rw [Real.log_inv] at aux_sym_7560
  have hk := mul_le_mul_of_nonneg_left aux_sym_7560 h1x.le
  have e : (1 - X) * ((1 - X)⁻¹ - 1) = X := by
    field_simp
    ring
  nlinarith

private lemma aux_le_lem_4065 {T x : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * T⁻¹ ^ 10) :
    Real.binEntropy x ≤ 41 * T⁻¹ ^ 9 := by
  have aux_sym_4786 : 0 < T := by linarith
  set t := T⁻¹ with ht
  have aux_sym_9449 : 0 < t := inv_pos.2 aux_sym_4786
  have htT : t * T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
  have aux_sym_799 : t ≤ 1 / 100 := by nlinarith
  have h_step_6817 : t ^ 10 ≤ t ^ 9 * (1 / 100) := by
    have : t ^ 10 = t ^ 9 * t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left aux_sym_799 (by positivity)
  have h_step_56085 : t ^ 9 ≤ 1 := pow_le_one₀ aux_sym_9449.le (by linarith)
  set X := 4 * t ^ 10 with hX
  have h_step_54353 : 0 < X := by positivity
  have hX2 : X ≤ 2⁻¹ := by nlinarith
  have hmono : Real.binEntropy x ≤ Real.binEntropy X :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, hx.trans hX2⟩ ⟨h_step_54353.le, hX2⟩ hx
  have hB := aux_le_lem_3857 (X := X) (by linarith)
  have h_step_19400 : Real.log X = Real.log 4 - 10 * Real.log T := by
    rw [hX, Real.log_mul (by norm_num) (by positivity), Real.log_pow, ht, Real.log_inv]
    push_cast
    ring
  have h_step_25706 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h_step_8625 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos aux_sym_4786
    linarith
  have hA : Real.negMulLog X ≤ 40 * t ^ 9 := by
    unfold Real.negMulLog
    rw [h_step_19400]
    have h1 : -X * (Real.log 4 - 10 * Real.log T) ≤ X * (10 * T) := by
      nlinarith [mul_nonneg h_step_54353.le h_step_25706, mul_le_mul_of_nonneg_left h_step_8625 h_step_54353.le]
    have h2 : X * (10 * T) = 40 * t ^ 9 * (t * T) := by
      rw [hX]
      ring
    rw [htT, mul_one] at h2
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub X] at hmono
  linarith

theorem sqrt_le_lem_55 {T e' τ r o l : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e') (he : e' ≤ (T ^ 6)⁻¹) (h_step_31128 : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (hr0 : 0 ≤ r) (hr : r ≤ (T ^ 10)⁻¹) (ho : o ≤ (T ^ 6)⁻¹) (h_step_17229 : 0 ≤ l)
    (hl : l ≤ 2 * T) :
    (70 * e' + 20 * aux_sym_2300 (2 * r + 2 * τ) (4 * T)) +
        Real.sqrt (2 * o + 2 * (70 * e' + 20 * aux_sym_2300 (2 * r + 2 * τ) (4 * T)) * Real.sqrt l) ≤
      3 / (8 * T) := by
  have aux_sym_4786 : 0 < T := by linarith
  rw [← inv_pow] at he hτ hr ho
  set t := T⁻¹ with ht
  have aux_sym_9449 : 0 < t := inv_pos.2 aux_sym_4786
  have htT : t * T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
  have aux_sym_799 : t ≤ 1 / 100 := by nlinarith
  have h_step_37723 : t ≤ 1 := by linarith
  have aux_sym_10698 : t ^ 12 ≤ t ^ 10 := pow_le_pow_of_le_one aux_sym_9449.le h_step_37723 (by norm_num)
  have h_step_29734 : t ^ 12 ≤ t ^ 9 := pow_le_pow_of_le_one aux_sym_9449.le h_step_37723 (by norm_num)
  have h_step_12364 : t ^ 9 ≤ t ^ 8 := pow_le_pow_of_le_one aux_sym_9449.le h_step_37723 (by norm_num)
  have h_step_23730 : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one aux_sym_9449.le h_step_37723 (by norm_num)
  have aux_sym_8279 : t ^ 6 ≤ t ^ 4 * (1 / 100) := by
    have h : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one aux_sym_9449.le h_step_37723 (by norm_num)
    have : t ^ 5 = t ^ 4 * t := by ring
    have h2 := mul_le_mul_of_nonneg_left aux_sym_799 (by positivity : (0 : ℝ) ≤ t ^ 4)
    linarith
  have aux_sym_2364 : t ^ 4 ≤ t * (1 / 100) ^ 3 := by
    have h3 : t ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ aux_sym_9449.le aux_sym_799 3
    have : t ^ 4 = t * t ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 aux_sym_9449.le
  have p2 : t ^ 2 ≤ t * (1 / 100) := by
    have : t ^ 2 = t * t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left aux_sym_799 aux_sym_9449.le
  have h_step_53984 : 3 / (8 * T) = 3 * t / 8 := by
    rw [ht]
    field_simp
  rw [h_step_53984]
  set x := 2 * r + 2 * τ with h_step_5469
  have hx0 : 0 ≤ x := by linarith
  have hx : x ≤ 4 * t ^ 10 := by linarith
  set F := aux_sym_2300 x (4 * T) with h_step_29193
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hH : Real.binEntropy x ≤ 41 * t ^ 9 := aux_le_lem_4065 hT hx0 hx
  have h_step_14262 : x * (4 * T) ≤ 16 * t ^ 9 := by
    have h1 : x * (4 * T) ≤ 4 * t ^ 10 * (4 * T) := mul_le_mul_of_nonneg_right hx (by positivity)
    have h2 : 4 * t ^ 10 * (4 * T) = 16 * t ^ 9 * (t * T) := by ring
    rw [htT, mul_one] at h2
    linarith
  have aux_sym_4641 : F ^ 2 ≤ 57 * t ^ 9 := by
    have hle : F ≤ √(57 * t ^ 9) := by
      rw [h_step_29193]
      unfold aux_sym_2300
      exact Real.sqrt_le_sqrt (by linarith)
    have := pow_le_pow_left₀ hF0 hle 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hF : F ≤ 8 * t ^ 4 := by
    have h : F ^ 2 ≤ (8 * t ^ 4) ^ 2 := by
      have : (8 * t ^ 4) ^ 2 = 64 * t ^ 8 := by ring
      linarith
    exact (pow_le_pow_iff_left₀ hF0 (by positivity) two_ne_zero).1 h
  set ε := 70 * e' + 20 * F with h_step_14735
  have hε0 : 0 ≤ ε := by linarith
  have hε : ε ≤ 161 * t ^ 4 := by linarith
  have aux_sym_5187 : e' ^ 2 ≤ t ^ 12 := by
    have := pow_le_pow_left₀ he0 he 2
    rw [← pow_mul] at this
    exact this
  have hε2 : ε ^ 2 ≤ 56000 * t ^ 9 := by
    have h : ε ^ 2 ≤ 2 * (70 * e') ^ 2 + 2 * (20 * F) ^ 2 := by
      nlinarith [sq_nonneg (70 * e' - 20 * F)]
    have h1 : 2 * (70 * e') ^ 2 + 2 * (20 * F) ^ 2 = 9800 * e' ^ 2 + 800 * F ^ 2 := by ring
    linarith
  have h_step_26918 : 0 ≤ √l := Real.sqrt_nonneg _
  have h_step_402 : ε * √l ≤ 335 * t ^ 4 := by
    have h1 : (ε * √l) ^ 2 = ε ^ 2 * l := by rw [mul_pow, Real.sq_sqrt h_step_17229]
    have h2 : ε ^ 2 * l ≤ 56000 * t ^ 9 * (2 * T) :=
      mul_le_mul hε2 hl h_step_17229 (by positivity)
    have h3 : 56000 * t ^ 9 * (2 * T) = 112000 * t ^ 8 * (t * T) := by ring
    rw [htT, mul_one] at h3
    have h : (ε * √l) ^ 2 ≤ (335 * t ^ 4) ^ 2 := by
      have : (335 * t ^ 4) ^ 2 = 112225 * t ^ 8 := by ring
      have h_step_21241 : 0 ≤ t ^ 8 := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg hε0 h_step_26918) (by positivity) two_ne_zero).1 h
  have aux_sym_7472 : 2 * o + 2 * ε * √l ≤ (26 * t ^ 2) ^ 2 := by
    have : (26 * t ^ 2) ^ 2 = 676 * t ^ 4 := by ring
    have h2 : 2 * ε * √l = 2 * (ε * √l) := by ring
    linarith
  have hsq : √(2 * o + 2 * ε * √l) ≤ 26 * t ^ 2 := by
    calc √(2 * o + 2 * ε * √l) ≤ √((26 * t ^ 2) ^ 2) := Real.sqrt_le_sqrt aux_sym_7472
      _ = 26 * t ^ 2 := Real.sqrt_sq (by positivity)
  linarith

end aux_sym_10207.AuxNs4430.LogSqrtNs3
