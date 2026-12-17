module

public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs5643.AuxNs2

def logSqrtDef_8 (C₀ T h Θ Λ r M L R aux_sym_491 o S σ ϖ : ℝ) (K : ℕ) (Q u X Y : ℝ) : Prop :=
  (Q = Θ ^ K) ∧ (u = T ^ ((1 : ℝ) / 10)) ∧
  (X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ∧ (Y = h * T ^ 6) ∧ (1000 ≤ K) ∧
  (1 ≤ Θ) ∧ (0 < T) ∧ (1 ≤ T) ∧ (0 < r) ∧ (0 ≤ C₀) ∧ (Θ ^ 2 ≤ Q) ∧ ((10 : ℝ) ^ 6 ≤ Q) ∧ (0 < Q) ∧
  (1 ≤ Q) ∧ (100 * Θ ≤ Q) ∧ (∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T) ∧ (∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b) ∧
  (∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1)) ∧ (Q ≤ T) ∧ (T ^ 10 ≤ h) ∧ (0 < h) ∧
  (1 ≤ h) ∧ (0 < T⁻¹) ∧ (T⁻¹ ≤ 1) ∧ (0 < ϖ) ∧ (ϖ ≤ h) ∧ (T ≤ ϖ) ∧ (1 ≤ ϖ) ∧ (0 < 1 / ϖ) ∧
  (1 / ϖ ≤ T⁻¹) ∧ (ϖ * (1 / ϖ) = 1) ∧ (0 < u) ∧ (Q ^ 1000 ≤ u) ∧ (1 ≤ u) ∧ (u ≤ T) ∧ (0 < u⁻¹) ∧
  (u * u⁻¹ = 1) ∧ (u⁻¹ ≤ 1) ∧ (T⁻¹ ≤ u⁻¹) ∧ (o ≤ u⁻¹) ∧ (T ^ (-(9 / 10 : ℝ)) = u * T⁻¹) ∧
  (∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1) ∧ (1 ≤ Real.log T) ∧ (1 ≤ h * T) ∧ (Real.log T ≤ Θ) ∧
  (Real.log S = 3 * Real.log (h * T)) ∧ (0 ≤ Real.log S) ∧ (Real.log S ≤ 3 * Q) ∧ (0 ≤ M * L) ∧
  (M * L ≤ Θ ^ 2) ∧ (0 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ^ 2 = M * L) ∧
  (1 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ≤ Θ) ∧ (1 ≤ σ) ∧ (σ ≤ Q) ∧ (σ ≤ T) ∧
  (Real.log (σ / T⁻¹) = Real.log σ + Real.log T) ∧ (0 ≤ Real.log σ) ∧ (Real.log σ ≤ Real.log T) ∧
  (0 ≤ Real.log (σ / T⁻¹)) ∧ (1 + Real.log (σ / T⁻¹) ≤ Q) ∧ (1 ≤ r ^ 2) ∧ (r ≤ r ^ 2) ∧
  (0 ≤ Real.sqrt (M * L) * Real.log T) ∧ (X * ϖ ≤ aux_sym_491) ∧ (R ≤ Q) ∧ (C₀ ≤ Q) ∧ (0 < aux_sym_491) ∧
  (aux_sym_491 ≤ Q * ϖ) ∧ (aux_sym_491 / ϖ ≤ Q) ∧ (0 ≤ aux_sym_491 / ϖ) ∧ (0 ≤ Real.log (6 * aux_sym_491)) ∧
  (Real.log (6 * aux_sym_491) ≤ 3 * Q) ∧ (aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ ≤ 3 * Q ^ 2) ∧
  (0 ≤ aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ) ∧ (0 ≤ Real.sqrt r) ∧ (1 ≤ Real.sqrt r) ∧ (Real.sqrt r ≤ r) ∧
  (Real.sqrt (r ^ 3) = r * Real.sqrt r) ∧ (1 ≤ r * Real.sqrt r) ∧ (r * Real.sqrt r ≤ Q ^ 2) ∧
  ((r * Real.sqrt r) ^ 2 = r ^ 3) ∧ (0 < T ^ 6) ∧ (1 ≤ T ^ 6) ∧ (0 ≤ Y) ∧ (h * T ≤ Y) ∧
  (T ^ 6 ≤ Y) ∧ (h ≤ Y) ∧ (1 ≤ Y) ∧ (S = h ^ 3 * T ^ 3) ∧ (Q ^ 11 * Y ≤ S / 10 ^ 9) ∧ (T ≤ S) ∧
  (T ^ 8 ≤ S) ∧ ((10 : ℝ) ^ 9 ≤ T) ∧ (S ^ 140 ≤ Λ)

theorem aux_lem_53 (C₀ T h Θ Λ r M L R aux_sym_491 o S σ ϖ : ℝ) (K : ℕ) (h_step_13652 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (aux_sym_7601 : Θ ^ (10000 * K) ≤ T) (h_step_6216 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_step_36435 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_step_45788 : M ≤ Θ) (aux_sym_9303 : 1 ≤ L) (h_step_35979 : L ≤ Θ)
    (h_step_32113 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ aux_sym_491)
    (h_step_23884 : aux_sym_491 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_step_6791 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (h_step_15412 : σ = Real.sqrt (M * L) + 1) (h_step_42201 : ϖ = 2 / 5 * h) :
    ∃ Q u X Y : ℝ, logSqrtDef_8 C₀ T h Θ Λ r M L R aux_sym_491 o S σ ϖ K Q u X Y := by
  have hK1 : 1000 * C₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil (1000 * C₀); rw [h_step_13652]; push_cast; linarith
  have hK : 1000 ≤ K := by exact_mod_cast (show (1000 : ℝ) ≤ K by linarith)
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have hr0 : 0 < r := by linarith
  have aux_sym_9176 : 0 ≤ C₀ := by linarith
  obtain ⟨Q, h_step_17269⟩ : ∃ Q : ℝ, Q = Θ ^ K := ⟨_, rfl⟩
  have h_step_8675 : Θ ^ 2 ≤ Q := by rw [h_step_17269]; exact pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_7507 : Θ ^ 3 ≤ Q := by rw [h_step_17269]; exact pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_40367 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := by gcongr
  have h_step_33621 : (10 : ℝ) ^ 6 ≤ Q := by norm_num at h_step_40367 ⊢; linarith
  have h_step_17208 : 0 < Q := by linarith
  have h_step_8187 : 1 ≤ Q := by linarith
  have h_step_41863 : 100 * Θ ≤ Q := by
    linarith [h_step_8675, mul_le_mul_of_nonneg_right hΘ (by linarith : (0 : ℝ) ≤ Θ)]
  have h_step_49029 : Q ^ 10000 ≤ T := by rw [h_step_17269, ← pow_mul, Nat.mul_comm]; exact aux_sym_7601
  have hQp : ∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T := fun n hn => (pow_le_pow_right₀ h_step_8187 hn).trans h_step_49029
  have h_step_12739 : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => pow_le_pow_right₀ h_step_8187 hab
  have hQs : ∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1) := fun k c hc => by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (hc.trans h_step_33621) (pow_pos h_step_17208 k).le]
  have h_step_18932 : Q ≤ T := by simpa using hQp 1 (by norm_num)
  have h_step_30416 : T ^ 10 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_6216
  have h_step_54568 : T ≤ h := (le_self_pow₀ aux_sym_9572 (by norm_num)).trans h_step_30416
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_23650 : 1 ≤ h := by linarith
  have aux_sym_9449 : 0 < T⁻¹ := inv_pos.2 aux_sym_4786
  have htT : T * T⁻¹ = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have aux_sym_799 : T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right aux_sym_9572 aux_sym_9449.le]
  have h_step_47700 : 0 < ϖ := by rw [h_step_42201]; linarith
  have h_step_34786 : ϖ ≤ h := by rw [h_step_42201]; linarith
  have h_step_24165 : T ≤ ϖ := by
    rw [h_step_42201]
    have : T ^ 2 ≤ T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hT aux_sym_4786.le]
  have h_step_44170 : 1 ≤ ϖ := by linarith
  have h_step_10530 : 0 < 1 / ϖ := one_div_pos.2 h_step_47700
  have h_step_38512 : 1 / ϖ ≤ T⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le aux_sym_4786 h_step_24165
  have h_step_29440 : ϖ * (1 / ϖ) = 1 := mul_one_div_cancel h_step_47700.ne'
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = T ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_6040 : u ^ 10 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_37183 : Q ^ 1000 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hu0.le ?_
    rw [h_step_6040, ← pow_mul]; exact hQp _ (by norm_num)
  have hu1 : 1 ≤ u := (one_le_pow₀ h_step_8187).trans h_step_37183
  have h_step_3958 : u ≤ T := by rw [← h_step_6040]; exact le_self_pow₀ hu1 (by norm_num)
  have h_step_29543 : 0 < u⁻¹ := inv_pos.2 hu0
  have h_step_22072 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have h_step_55912 : u⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hu1 h_step_29543.le]
  have htu : T⁻¹ ≤ u⁻¹ := by
    have := one_div_le_one_div_of_le hu0 h_step_3958; rwa [one_div, one_div] at this
  have aux_sym_1189 : o ≤ u⁻¹ := by
    refine h_step_6791.trans ?_
    rw [hud, ← Real.rpow_neg aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_23451 : T ^ (-(9 / 10 : ℝ)) = u * T⁻¹ := by
    rw [hud, ← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]; congr 1; norm_num
  have h_step_13519 : ∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1 := fun n hn => by
    rw [← h_step_22072]; exact mul_le_mul_of_nonneg_right ((h_step_12739 n 1000 hn).trans h_step_37183) h_step_29543.le
  have h_step_42826 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have h_step_17128 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_10141 : Real.log T ≤ Θ := (Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_23650)).trans h_step_36435
  have hlh : Real.log h ≤ Θ := (Real.log_le_log aux_sym_8602 (le_mul_of_one_le_right aux_sym_8602.le aux_sym_9572)).trans h_step_36435
  have h_step_34078 : Real.log S = 3 * Real.log (h * T) := by rw [hSd, Real.log_pow]; norm_num
  have h_step_26006 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_step_17128
  have h_step_40973 : 0 ≤ Real.log S := by rw [h_step_34078]; linarith
  have h_step_4669 : Real.log S ≤ 3 * Q := by rw [h_step_34078]; linarith
  have h_step_24629 : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have aux_sym_1008 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_9303
  have h_step_23100 : M * L ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul h_step_45788 h_step_35979 (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (M * L) := Real.sqrt_nonneg _
  have aux_sym_4074 : Real.sqrt (M * L) ^ 2 = M * L := Real.sq_sqrt h_step_24629
  have hs1 : 1 ≤ Real.sqrt (M * L) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt aux_sym_1008
  have h_step_56017 : Real.sqrt (M * L) ≤ Θ := (Real.sqrt_le_sqrt h_step_23100).trans_eq (Real.sqrt_sq (by linarith))
  have hσ1 : 1 ≤ σ := by rw [h_step_15412]; linarith
  have h_step_50796 : σ ≤ Q := by rw [h_step_15412]; linarith
  have h_step_52940 : σ ≤ T := by linarith
  have aux_sym_6910 : Real.log (σ / T⁻¹) = Real.log σ + Real.log T := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith : (0 : ℝ) < σ).ne' aux_sym_4786.ne']
  have h_step_8590 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_step_36901 : Real.log σ ≤ Real.log T := Real.log_le_log (by linarith) h_step_52940
  have h_step_41741 : 0 ≤ Real.log (σ / T⁻¹) := by rw [aux_sym_6910]; linarith
  have h_step_53166 : 1 + Real.log (σ / T⁻¹) ≤ Q := by rw [aux_sym_6910]; linarith
  have aux_sym_4352 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have h_step_27169 : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have h_step_26918 : 0 ≤ Real.sqrt (M * L) * Real.log T := mul_nonneg hs0 (by linarith)
  obtain ⟨X, h_step_37235⟩ : ∃ X : ℝ, X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) :=
    ⟨_, rfl⟩
  rw [← h_step_37235] at h_step_32113
  obtain ⟨E, h_step_24047⟩ : ∃ E : ℝ, E = Θ ^ (1000 * C₀) := ⟨_, rfl⟩
  rw [← h_step_24047] at h_step_23884
  have h_step_4984 : E ≤ Q := by
    rw [h_step_24047, h_step_17269, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_step_36657 hK1
  have h_step_31162 : X * ϖ ≤ aux_sym_491 := by rw [h_step_42201]; exact h_step_32113
  have h_step_18639 : aux_sym_491 ≤ ϖ * E := by rw [h_step_42201]; exact h_step_23884
  have hXE : X ≤ E := by
    by_contra hc; push_neg at hc; have := mul_lt_mul_of_pos_right hc h_step_47700; linarith
  have hA : 1000 ≤ 1000 * C₀ * r ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC₀ aux_sym_4352; linarith
  have hXR : 1000 * R ≤ X := by
    rw [h_step_37235]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2 - 1000) (by linarith : (0 : ℝ) ≤ R),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_step_26918]
  have hXC : 1000 * C₀ ≤ X := by
    rw [h_step_37235]
    have h1 : 1 ≤ r ^ 2 * R := one_le_mul_of_one_le_of_one_le aux_sym_4352 hR
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1000 * C₀),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_step_26918]
  have aux_sym_6679 : R ≤ Q := by linarith
  have h_step_36940 : C₀ ≤ Q := by linarith
  have h_step_53350 : 1000 * ϖ ≤ X * ϖ := mul_le_mul_of_nonneg_right (by linarith) h_step_47700.le
  have h_step_36071 : 0 < aux_sym_491 := by linarith
  have h_step_5091 : aux_sym_491 ≤ Q * ϖ := by linarith [mul_le_mul_of_nonneg_left h_step_4984 h_step_47700.le]
  have h_step_19509 : aux_sym_491 / ϖ ≤ Q := (div_le_iff₀ h_step_47700).2 h_step_5091
  have h_step_8895 : 0 ≤ aux_sym_491 / ϖ := div_nonneg h_step_36071.le h_step_47700.le
  have h_step_51715 : 0 ≤ Real.log (6 * aux_sym_491) := Real.log_nonneg (by linarith)
  have h_step_27150 : Real.log (6 * aux_sym_491) ≤ 3 * Q := by
    have h1 : 6 * aux_sym_491 ≤ h * Q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h_step_34786 h_step_17208.le,
        mul_nonneg (mul_nonneg aux_sym_8602.le h_step_17208.le) (by linarith : (0 : ℝ) ≤ Q - 6)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul aux_sym_8602.ne' (pow_pos h_step_17208 2).ne', Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos h_step_17208
    push_cast at h2
    linarith
  have h_step_21073 : aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ ≤ 3 * Q ^ 2 := by
    have a1 : aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ = aux_sym_491 / ϖ * Real.log (6 * aux_sym_491) := by ring
    have a2 : aux_sym_491 / ϖ * Real.log (6 * aux_sym_491) ≤ Q * (3 * Q) := mul_le_mul h_step_19509 h_step_27150 h_step_51715 h_step_17208.le
    linarith
  have h_step_10458 : 0 ≤ aux_sym_491 * Real.log (6 * aux_sym_491) / ϖ := div_nonneg (mul_nonneg h_step_36071.le h_step_51715) h_step_47700.le
  have h_step_55350 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have h_step_10169 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have h_step_40929 : 1 ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have h_step_25418 : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt h_step_27169).trans_eq (Real.sqrt_sq hr0.le)
  have h_step_19514 : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
    rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have h_step_30077 : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr h_step_40929
  have h_step_12424 : r * Real.sqrt r ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) h_step_55350 h_step_17208.le
  have h_step_31449 : (r * Real.sqrt r) ^ 2 = r ^ 3 := by rw [mul_pow, h_step_10169]; ring
  obtain ⟨Y, h_step_53363⟩ : ∃ Y : ℝ, Y = h * T ^ 6 := ⟨_, rfl⟩
  have aux_sym_2979 : 0 < T ^ 6 := pow_pos aux_sym_4786 6
  have h_step_5093 : 1 ≤ T ^ 6 := one_le_pow₀ aux_sym_9572
  have h_step_33655 : 0 ≤ Y := by rw [h_step_53363]; exact (mul_pos aux_sym_8602 aux_sym_2979).le
  have h_step_47424 : h * T ≤ Y := by
    rw [h_step_53363]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ aux_sym_9572 (by norm_num)) aux_sym_8602.le
  have h_step_52560 : T ^ 6 ≤ Y := by rw [h_step_53363]; exact le_mul_of_one_le_left aux_sym_2979.le h_step_23650
  have h_step_37103 : h ≤ Y := by rw [h_step_53363]; exact le_mul_of_one_le_right aux_sym_8602.le h_step_5093
  have h_step_40752 : 1 ≤ Y := by linarith
  have hS : S = h ^ 3 * T ^ 3 := by rw [hSd, mul_pow]
  have aux_sym_9862 : Q ^ 11 * Y ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), hS, h_step_53363]
    have e0 : (10 : ℝ) ^ 9 ≤ Q ^ 2 := by linarith [mul_le_mul h_step_33621 h_step_33621 (by norm_num) h_step_17208.le]
    have e1 : Q ^ 11 * 10 ^ 9 ≤ T :=
      calc Q ^ 11 * 10 ^ 9 ≤ Q ^ 11 * Q ^ 2 := mul_le_mul_of_nonneg_left e0 (pow_pos h_step_17208 11).le
        _ = Q ^ 13 := by ring
        _ ≤ T := hQp 13 (by norm_num)
    have e2 : T ^ 4 ≤ h ^ 2 :=
      ((pow_le_pow_right₀ aux_sym_9572 (by norm_num : 4 ≤ 10)).trans h_step_30416).trans
        (le_self_pow₀ h_step_23650 (by norm_num))
    calc Q ^ 11 * (h * T ^ 6) * 10 ^ 9 = (Q ^ 11 * 10 ^ 9) * (h * T ^ 6) := by ring
      _ ≤ T * (h * T ^ 6) := mul_le_mul_of_nonneg_right e1 (mul_pos aux_sym_8602 aux_sym_2979).le
      _ = h * T ^ 3 * T ^ 4 := by ring
      _ ≤ h * T ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left e2 (mul_pos aux_sym_8602 (pow_pos aux_sym_4786 3)).le
      _ = h ^ 3 * T ^ 3 := by ring
  have hTS : T ≤ S := by
    rw [hS]
    have aux_sym_9278 : T ≤ T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) h_step_23650) (pow_pos aux_sym_4786 3).le]
  have h_step_18991 : T ^ 8 ≤ S := by
    rw [hS]
    calc T ^ 8 ≤ T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ ≤ h := h_step_30416
      _ ≤ h ^ 3 := le_self_pow₀ h_step_23650 (by norm_num)
      _ ≤ h ^ 3 * T ^ 3 := le_mul_of_one_le_right (pow_pos aux_sym_8602 3).le (one_le_pow₀ aux_sym_9572)
  have h_step_5649 : (10 : ℝ) ^ 9 ≤ T := by
    have := hQp 2 (by norm_num); linarith [mul_le_mul h_step_33621 h_step_33621 (by norm_num) h_step_17208.le]
  have h_step_18481 : S ^ 140 ≤ Λ := by
    rw [hSd, ← pow_mul]; exact (pow_le_pow_right₀ h_step_17128 (by omega)).trans hΛ
  refine ⟨Q, u, X, Y, ?_⟩
  unfold logSqrtDef_8
  exact ⟨h_step_17269, hud, h_step_37235, h_step_53363, hK, h_step_36657, aux_sym_4786, aux_sym_9572, hr0, aux_sym_9176, h_step_8675, h_step_33621, h_step_17208, h_step_8187, h_step_41863, hQp,
    h_step_12739, hQs, h_step_18932, h_step_30416, aux_sym_8602, h_step_23650, aux_sym_9449, aux_sym_799, h_step_47700, h_step_34786, h_step_24165, h_step_44170, h_step_10530, h_step_38512, h_step_29440,
    hu0, h_step_37183, hu1, h_step_3958, h_step_29543, h_step_22072, h_step_55912, htu, aux_sym_1189, h_step_23451, h_step_13519, h_step_42826, h_step_17128, h_step_10141, h_step_34078,
    h_step_40973, h_step_4669, h_step_24629, h_step_23100, hs0, aux_sym_4074, hs1, h_step_56017, hσ1, h_step_50796, h_step_52940, aux_sym_6910, h_step_8590, h_step_36901, h_step_41741,
    h_step_53166, aux_sym_4352, h_step_27169, h_step_26918, h_step_31162, aux_sym_6679, h_step_36940, h_step_36071, h_step_5091, h_step_19509, h_step_8895, h_step_51715, h_step_27150, h_step_21073,
    h_step_10458, h_step_55350, h_step_40929, h_step_25418, h_step_19514, h_step_30077, h_step_12424, h_step_31449, aux_sym_2979, h_step_5093, h_step_33655, h_step_47424, h_step_52560, h_step_37103,
    h_step_40752, hS, aux_sym_9862, hTS, h_step_18991, h_step_5649, h_step_18481⟩

end aux_sym_10207.AuxNs259.AuxNs5643.AuxNs2
