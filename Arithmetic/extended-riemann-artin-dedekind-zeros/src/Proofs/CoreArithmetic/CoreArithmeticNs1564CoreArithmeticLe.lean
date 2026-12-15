module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs2752.CoreArithmeticNs1564

theorem core_arithmetic_le_lem_3420 {Θ T : ℝ} {c k p : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hk : 0 < k) (hp : k * p ≤ c) :
    Θ ^ p ≤ T ^ ((k : ℝ)⁻¹) := by
  have h0 : 0 ≤ Θ ^ p := pow_nonneg (by linarith) _
  have h1 : (Θ ^ p) ^ k ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by rw [Nat.mul_comm]; exact hp)).trans hT
  calc Θ ^ p = ((Θ ^ p) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by omega)).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0 _) h1 (by positivity)

theorem log_le_lem_134 {T : ℝ} (hT : 0 < T) (hs : (100 : ℝ) ^ 10 ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹)) :
    30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
  have hsq : T ^ (1 / 1000 : ℝ) = (T ^ (((2000 : ℕ) : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hl : Real.log T ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) / ((2000 : ℕ) : ℝ)⁻¹ :=
    Real.log_le_rpow_div hT.le (by norm_num)
  have hs0 : (0 : ℝ) ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hT.le _
  rw [hsq]
  generalize T ^ (((2000 : ℕ) : ℝ)⁻¹) = s at hl hs0 hs
  rw [div_inv_eq_mul] at hl
  norm_num at hl
  nlinarith [mul_le_mul_of_nonneg_right hs hs0]

theorem core_arithmetic_le_lem_2510 {T Θ A : ℝ} (hT : 0 < T) (hΘ : 100 ≤ Θ)
    (hp : Θ ^ (⌈A⌉₊ + 1) ≤ T ^ (((19683 : ℕ) : ℝ)⁻¹)) : T ^ (-((1 / 3 : ℝ) ^ 9)) ≤ Θ ^ (-A) / 100 := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have hA : Θ ^ (A + 1) ≤ Θ ^ (⌈A⌉₊ + 1) := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286; push_cast; linarith [Nat.le_ceil A]
  have e1 : T ^ (((19683 : ℕ) : ℝ)⁻¹) = T ^ ((1 / 3 : ℝ) ^ 9) := by norm_num
  have e2 : (Θ ^ (A + 1))⁻¹ ≤ Θ ^ (-A) / 100 := by
    rw [Real.rpow_add h_le_hyp_6660, Real.rpow_one, Real.rpow_neg h_le_hyp_6660.le, mul_inv]
    have hpa : (0 : ℝ) < (Θ ^ A)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos h_le_hyp_6660 _)
    have hti : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ h_le_hyp_6660 (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left hti hpa.le
    linarith
  rw [Real.rpow_neg hT.le]
  refine le_trans ?_ e2
  exact inv_anti₀ (Real.rpow_pos_of_pos h_le_hyp_6660 _) (by rw [← e1]; exact hA.trans hp)

theorem core_arithmetic_le_lem_2640 {ConvexMeasureNs1758 : ℕ} {Θ A : ℝ} (hΘ : 100 ≤ Θ) (h_step_hyp_35444 : (ConvexMeasureNs1758 : ℝ) ≤ Θ) :
    (ConvexMeasureNs1758 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have e : Θ ^ (-(A + 2)) = Θ ^ (-A) / Θ ^ 2 := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub h_le_hyp_6660, Real.rpow_two]
  rw [e]
  have hpos : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_le_hyp_6660 _
  have h_le_hyp_11280 : (ConvexMeasureNs1758 : ℝ) * 100 ≤ Θ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ConvexMeasureNs1758]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left h_le_hyp_11280 hpos.le]

theorem log_le_lem_798 {CoreArithmeticNs812 n κ ArtinGaloisNs2082 : ℕ} {ϖ h Θ T : ℝ} (hΘ : 100 ≤ Θ) (h_le_hyp_9932 : (CoreArithmeticNs812 : ℝ) ≤ Θ) (h_le_hyp_1174 : (n : ℝ) ≤ Θ)
    (h_le_hyp_4042 : (κ : ℝ) ≤ Θ) (h_le_hyp_1286 : 1 ≤ (κ : ℝ) * n) (log_le_fld_16 : 1 ≤ (ArtinGaloisNs2082 : ℝ)) (h_log_le_hyp_632 : Real.log ArtinGaloisNs2082 ≤ Θ)
    (h_ne_zero_hyp_1776 : 0 ≤ ϖ) (hϖ : ϖ ≤ h) (hT : Θ ^ 10 ≤ T) :
    0 ≤ (CoreArithmeticNs812 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n))) ∧
      (CoreArithmeticNs812 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n))) ≤ h * T / 4 := by
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h_log_le_hyp_382 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_le_hyp_1286
  have h_log_le_hyp_270 : 0 ≤ Real.log (ArtinGaloisNs2082 : ℝ) := Real.log_nonneg log_le_fld_16
  have h_log_hyp_328 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < κ * n by linarith)
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul h_le_hyp_4042 h_le_hyp_1174 (by positivity) (by linarith)
    nlinarith
  have h_le_hyp_4022 : 0 ≤ Real.log (ArtinGaloisNs2082 : ℝ) + (CoreArithmeticNs812 : ℝ) * n + CoreArithmeticNs812 * Real.log ((κ : ℝ) * n) :=
    add_nonneg (add_nonneg h_log_le_hyp_270 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_382)
  have hL : Real.log (ArtinGaloisNs2082 : ℝ) + (CoreArithmeticNs812 : ℝ) * n + CoreArithmeticNs812 * Real.log ((κ : ℝ) * n) ≤ 3 * Θ ^ 3 := by
    have a1 : (CoreArithmeticNs812 : ℝ) * n ≤ Θ * Θ := mul_le_mul h_le_hyp_9932 h_le_hyp_1174 (by positivity) (by linarith)
    have a2 : (CoreArithmeticNs812 : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul h_le_hyp_9932 h_log_hyp_328 h_log_le_hyp_382 (by linarith)
    have mvpoly_poly_eq_lem_1986 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    have polynomial_rings_eq_lem_4406 : Θ ≤ Θ ^ 2 := by nlinarith
    nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) h_le_hyp_4022), ?_⟩
  have hn2 : (n : ℝ) + 1 ≤ 2 * Θ := by linarith
  have e1 : (CoreArithmeticNs812 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n)))
      ≤ Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) := by
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    have infPlaceFinPlaceDiscrDef : 0 ≤ h := le_trans h_ne_zero_hyp_1776 hϖ
    gcongr
  have h_le_hyp_12202 : (24 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have e2 : 24 * Θ ^ 8 ≤ T := by
    have h_step_hyp_48100 : Θ ^ 2 * Θ ^ 8 = Θ ^ 10 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_12202 (show (0 : ℝ) ≤ Θ ^ 8 by positivity)]
  have matrix_linear_eq_lem_9940 : Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) = h * (6 * Θ ^ 8) := by ring
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ h by linarith)
  linarith

theorem log_prop_lem_32 {CoreArithmeticNs812 n κ ArtinGaloisNs2082 : ℕ} {ϖ h CoreArithmeticNs1612 t₁ t₂ t₃ t₄ : ℝ} (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ))
    (log_le_fld_16 : 1 ≤ (ArtinGaloisNs2082 : ℝ)) (hh : 1 ≤ h) (hϖ : ϖ ≤ h)
    (h₁ : 0 ≤ t₁) (h₁' : t₁ * 100 ≤ h) (h₂ : 0 ≤ t₂) (h₂' : t₂ * 100 ≤ h) (h₃ : 0 ≤ t₃)
    (h₃' : t₃ * 100 ≤ h) (h₄ : 0 ≤ t₄) (h_step_hyp_36200 : t₄ * 100 ≤ h) (h_le_hyp_8244 : (CoreArithmeticNs812 : ℝ) * (CoreArithmeticNs812 + 1) + 1 ≤ CoreArithmeticNs1612) :
    5 * ((5 * (n : ℝ))⁻¹ * ((CoreArithmeticNs812 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n))) + t₁)
        + t₂) + t₃ + t₄
      ≤ CoreArithmeticNs1612 * h * (κ * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log (κ * n)) := by
  have core_arithmetic_le_lem_1142 : (n : ℝ) ≠ 0 := by linarith
  have h_le_hyp_1286 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have h_log_le_hyp_382 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_le_hyp_1286
  have h_log_le_hyp_270 : 0 ≤ Real.log (ArtinGaloisNs2082 : ℝ) := Real.log_nonneg log_le_fld_16
  have hB1 : 1 ≤ Real.log (ArtinGaloisNs2082 : ℝ) + n + Real.log ((κ : ℝ) * n) := by linarith
  have h_le_hyp_14076 : (1 : ℝ) ≤ κ * (n + 1) := one_le_mul_of_one_le_of_one_le hκ (by linarith)
  have h_step_hyp_9322 : (1 : ℝ) ≤ κ * (n + 1) * n * (Real.log ArtinGaloisNs2082 + n + Real.log (κ * n)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_hyp_14076 hn) hB1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = h * (κ * (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log (κ * n)) := ⟨_, rfl⟩
  have h_step_hyp_40060 : h ≤ P := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_9322 (show (0 : ℝ) ≤ h by linarith)
    rw [hP]; linarith
  have h_log_hyp_276 : Real.log (ArtinGaloisNs2082 : ℝ) + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log ((κ : ℝ) * n)
      ≤ (CoreArithmeticNs812 + 1) * (Real.log ArtinGaloisNs2082 + n + Real.log (κ * n)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) CoreArithmeticNs812) h_log_le_hyp_270]
  have e1 : 5 * ((5 * (n : ℝ))⁻¹ * ((CoreArithmeticNs812 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n)))
        + t₁) + t₂) + t₃ + t₄
      = (CoreArithmeticNs812 : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n)))
        + ((n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄) := by
    field_simp
    ring
  rw [e1]
  have e2 : (CoreArithmeticNs812 : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n)))
      ≤ CoreArithmeticNs812 * (CoreArithmeticNs812 + 1) * P := by
    have h_le_hyp_4022 : 0 ≤ Real.log (ArtinGaloisNs2082 : ℝ) + (CoreArithmeticNs812 : ℝ) * n + CoreArithmeticNs812 * Real.log ((κ : ℝ) * n) :=
      add_nonneg (add_nonneg h_log_le_hyp_270 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_382)
    calc _ ≤ (CoreArithmeticNs812 : ℝ) * h * n * (κ * (n + 1) * ((CoreArithmeticNs812 + 1) * (Real.log ArtinGaloisNs2082 + n + Real.log (κ * n)))) := by
          gcongr
      _ = _ := by rw [hP]; ring
  have h_le_hyp_13910 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have matrix_linear_eq_lem_9940 : (n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄ ≤ P := by
    have := mul_le_of_le_one_left h₁ h_le_hyp_13910
    linarith
  have hP0 : 0 ≤ P := by linarith
  calc _ ≤ CoreArithmeticNs812 * (CoreArithmeticNs812 + 1) * P + P := add_le_add e2 matrix_linear_eq_lem_9940
    _ = ((CoreArithmeticNs812 : ℝ) * (CoreArithmeticNs812 + 1) + 1) * P := by ring
    _ ≤ CoreArithmeticNs1612 * P := mul_le_mul_of_nonneg_right h_le_hyp_8244 hP0
    _ = _ := by rw [hP]; ring

theorem log_le_lem_1132 {IsMatrixLinearEqPred1664 n κ ArtinGaloisNs2082 : ℕ} {Θ S : ℝ} (hΘ : 100 ≤ Θ) (hC : (IsMatrixLinearEqPred1664 : ℝ) + 1 ≤ Θ) (h_le_hyp_1174 : (n : ℝ) ≤ Θ)
    (h_le_hyp_4042 : (κ : ℝ) ≤ Θ) (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ)) (log_le_fld_16 : 1 ≤ (ArtinGaloisNs2082 : ℝ)) (h_log_le_hyp_632 : Real.log ArtinGaloisNs2082 ≤ Θ)
    (hS : Θ ^ 6 ≤ S) :
    (κ * (n + 1) : ℝ) * Real.log (2 * ((ArtinGaloisNs2082 : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664) + 1) ≤ S := by
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h_le_hyp_1286 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have h_lt_hyp_730 : (0 : ℝ) < ArtinGaloisNs2082 := by linarith
  have val_fld_5594 : (0 : ℝ) < (IsMatrixLinearEqPred1664 : ℝ) + 1 := by positivity
  have h_lt_hyp_1154 : (0 : ℝ) < (κ : ℝ) * n := by linarith
  have hB' : (ArtinGaloisNs2082 : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664 ≤ (ArtinGaloisNs2082 : ℝ) * ((IsMatrixLinearEqPred1664 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664 := by
    gcongr; linarith
  have h_le_hyp_1064 : 1 ≤ (ArtinGaloisNs2082 : ℝ) * ((IsMatrixLinearEqPred1664 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le log_le_fld_16 (one_le_pow₀ (by linarith)))
      (one_le_pow₀ h_le_hyp_1286)
  have hB0 : 0 ≤ (ArtinGaloisNs2082 : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664 := by positivity
  have h_log_hyp_282 : Real.log (2 * ((ArtinGaloisNs2082 : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664) + 1)
      ≤ Real.log (3 * ((ArtinGaloisNs2082 : ℝ) * ((IsMatrixLinearEqPred1664 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_log_eq_hyp_6 : Real.log (3 * ((ArtinGaloisNs2082 : ℝ) * ((IsMatrixLinearEqPred1664 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664))
      = Real.log 3 + Real.log ArtinGaloisNs2082 + n * Real.log ((IsMatrixLinearEqPred1664 : ℝ) + 1) + IsMatrixLinearEqPred1664 * Real.log ((κ : ℝ) * n) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul h_lt_hyp_730.ne' (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [h_log_eq_hyp_6] at h_log_hyp_282
  have core_arithmetic_le_lem_1308 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h_step_hyp_906 : Real.log ((IsMatrixLinearEqPred1664 : ℝ) + 1) ≤ Θ := by
    have := Real.log_le_sub_one_of_pos val_fld_5594; linarith
  have h_le_hyp_1234 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos h_lt_hyp_1154
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul h_le_hyp_4042 h_le_hyp_1174 (by positivity) (by linarith)
    nlinarith
  have h_log_le_hyp_518 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_le_hyp_1286
  have a1 : (n : ℝ) * Real.log ((IsMatrixLinearEqPred1664 : ℝ) + 1) ≤ Θ * Θ :=
    mul_le_mul h_le_hyp_1174 h_step_hyp_906 (Real.log_nonneg (by linarith)) (by linarith)
  have a2 : (IsMatrixLinearEqPred1664 : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul (by linarith) h_le_hyp_1234 h_log_le_hyp_518 (by linarith)
  have mvpoly_poly_eq_lem_1986 : Θ ≤ Θ ^ 2 := by nlinarith
  have polynomial_rings_eq_lem_4406 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
  have hsum : Real.log (2 * ((ArtinGaloisNs2082 : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664) + 1) ≤ 4 * Θ ^ 3 := by nlinarith
  have hd : (κ * (n + 1) : ℝ) ≤ 2 * Θ ^ 2 := by nlinarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * ((ArtinGaloisNs2082 : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664) + 1) := Real.log_nonneg (by linarith)
  have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Θ by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 5)
  calc (κ * (n + 1) : ℝ) * Real.log (2 * ((ArtinGaloisNs2082 : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664) + 1)
      ≤ (2 * Θ ^ 2) * (4 * Θ ^ 3) := mul_le_mul hd hsum h_ne_zero_hyp_608 (by positivity)
    _ ≤ Θ ^ 6 := by nlinarith
    _ ≤ S := hS

end ArtinDedekindLSeries.Base.CoreArithmeticNs2752.CoreArithmeticNs1564
