module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CombinatoricsGraphNs608

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Filter

theorem log_card_le_lem_154 (LinearRecurrenceNs138 : ℕ) {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) [NeZero N] (hm : 1 ≤ m) (hκ : 1 ≤ κ)
    (h_step_hyp_38796 : IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N) :
    Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤
      κ * (m + 1) * (Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) := by
  obtain ⟨coeff_ne_zero_of_val_lem, hinj, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_step_hyp_38796
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_card_le_hyp_188 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hm1
  have h_le_hyp_10382 : (0 : ℝ) ≤ LinearRecurrenceNs138 := Nat.cast_nonneg LinearRecurrenceNs138
  set B : ℝ := (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 with h_step_hyp_21066
  have hB0 : 0 ≤ B := by positivity
  set b : ℤ := ⌊B⌋ with h_step_hyp_54758
  have polynomial_rings_eq_lem_496 : 0 ≤ b := Int.floor_nonneg.mpr hB0
  have h_le_hyp_3448 : (b : ℝ) ≤ B := Int.floor_le B
  have h_mem_hyp_1810 : (0 : ℝ) ≤ b := by exact_mod_cast polynomial_rings_eq_lem_496
  let T : Finset (MatrixLinearNs1586 κ m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-b) b
  have hmem : ∀ x, convexMeasureDef_790 𝓔 N x ∈ T := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h1 := abs_le.mp (supp_coeff_le_of_mvpoly_poly_lem_80 x α)
    rw [Finset.mem_Icc]
    constructor
    · have h2 : -(convexMeasureDef_790 𝓔 N x α) ≤ b := Int.le_floor.mpr (by push_cast; linarith [h1.1])
      omega
    · exact Int.le_floor.mpr h1.2
  have hcard : Fintype.card (MatrixLinearNs2330 𝓔 N) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun x => (⟨convexMeasureDef_790 𝓔 N x, hmem x⟩ : T))
      (fun x y hxy => hinj (congrArg Subtype.val hxy))
    simpa using h
  have e2 : b + 1 - -b = 2 * b + 1 := by ring
  have h_mem_hyp_1064 : T.card = (2 * b + 1).toNat ^ (κ * (m + 1)) := by
    simp only [T, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    rw [e2]
  have hcR : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (2 * (b : ℝ) + 1) ^ (κ * (m + 1)) := by
    have h1 : ((2 * b + 1).toNat : ℝ) = 2 * (b : ℝ) + 1 := by
      have h0 : ((2 * b + 1).toNat : ℤ) = 2 * b + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h0
    calc (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * b + 1).toNat : ℝ) ^ (κ * (m + 1)) := by rw [h_mem_hyp_1064, Nat.cast_pow]
      _ = _ := by rw [h1]
  have hpos : (0 : ℝ) < Fintype.card (MatrixLinearNs2330 𝓔 N) := by
    have : Nonempty (MatrixLinearNs2330 𝓔 N) := by
      obtain ⟨e, he⟩ := coeff_ne_zero_of_val_lem
      exact ⟨(⟨e, he⟩, fun _ => 0)⟩
    exact_mod_cast Fintype.card_pos
  have hb1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by linarith
  have val_fld_5668 : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hpos hcR
  have hL2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (2 * B + 1) :=
    Real.log_le_log hb1 (by linarith)
  have val_fld_1154 : B ≤ (N : ℝ) * ((LinearRecurrenceNs138 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 := by
    rw [h_step_hyp_21066]
    gcongr <;> linarith
  have h_le_hyp_11368 : (1 : ℝ) ≤ (N : ℝ) * ((LinearRecurrenceNs138 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 := by
    have h1 : (1 : ℝ) ≤ ((LinearRecurrenceNs138 : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ LinearRecurrenceNs138 := one_le_pow₀ h_card_le_hyp_188
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have val_fld_4070 : (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have val_fld_5594 : ((LinearRecurrenceNs138 : ℝ) + 1) ^ m ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have hK0 : ((κ : ℝ) * m) ^ LinearRecurrenceNs138 ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith))
  have h_log_hyp_74 : Real.log (3 * ((N : ℝ) * ((LinearRecurrenceNs138 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138)) =
      Real.log 3 + Real.log N + m * Real.log ((LinearRecurrenceNs138 : ℝ) + 1) + LinearRecurrenceNs138 * Real.log ((κ : ℝ) * m) := by
    have e : 3 * ((N : ℝ) * ((LinearRecurrenceNs138 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138) =
        3 * (N : ℝ) * ((LinearRecurrenceNs138 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 := by ring
    rw [e, Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num) val_fld_4070) val_fld_5594) hK0,
      Real.log_mul (mul_ne_zero (by norm_num) val_fld_4070) val_fld_5594, Real.log_mul (by norm_num) val_fld_4070,
      Real.log_pow, Real.log_pow]
  have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h_log_hyp_572 : Real.log ((LinearRecurrenceNs138 : ℝ) + 1) ≤ LinearRecurrenceNs138 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (LinearRecurrenceNs138 : ℝ) + 1)
    linarith
  have h_log_hyp_524 : 0 ≤ Real.log ((κ : ℝ) * m) := Real.log_nonneg h_card_le_hyp_188
  have hS : Real.log (2 * B + 1) ≤ Real.log N + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m) := by
    have h3 : Real.log (2 * B + 1) ≤
        Real.log (3 * ((N : ℝ) * ((LinearRecurrenceNs138 : ℝ) + 1) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h_lt_hyp_1426 : (m : ℝ) * Real.log ((LinearRecurrenceNs138 : ℝ) + 1) ≤ m * LinearRecurrenceNs138 :=
      mul_le_mul_of_nonneg_left h_log_hyp_572 (by linarith)
    rw [h_log_hyp_74] at h3
    nlinarith [h_lt_hyp_1426, h3, h_log_le_hyp_354, hm1, h_log_hyp_524]
  have hK : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) := by positivity
  calc Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * (b : ℝ) + 1) := val_fld_5668
    _ ≤ (κ : ℝ) * ((m : ℝ) + 1) * Real.log (2 * B + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hL2 hK
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hK

end ArtinDedekindLSeries.Base.CombinatoricsGraphNs608
