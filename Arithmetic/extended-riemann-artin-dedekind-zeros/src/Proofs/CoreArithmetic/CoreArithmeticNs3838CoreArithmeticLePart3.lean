module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

open Classical

theorem core_arithmetic_le_lem_3656 (IsMatrixLinearEqPred1664 convexMeasureDef_830 : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (T ε₁ : ℝ) (κ r q₁ q' : ℕ), 100 ≤ T → 0 < ε₁ → ε₁ ≤ 1 / 10 → 1 ≤ r → 1 ≤ κ → 1 ≤ q₁ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ q' → (C / ε₁) ^ (2 * r) * T ^ c ≤ q₁ →
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ q' ∧ ((IsMatrixLinearEqPred1664 : ℝ) / ε₁) ^ (2 * r) * ((κ : ℝ) * r) ^ IsMatrixLinearEqPred1664 * T ^ convexMeasureDef_830 ≤ N ∧
      (N : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ r * ((κ : ℝ) * r) ^ IsMatrixLinearEqPred1664 * T ^ 4 ≤ q' ∧
      (q₁ : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ r * ((κ : ℝ) * r) ^ IsMatrixLinearEqPred1664 * T ^ convexMeasureDef_830 ≤ N ∧ ((IsMatrixLinearEqPred1664 : ℝ) / ε₁) ^ r * T ^ convexMeasureDef_830 ≤ q₁ := by
  refine ⟨(IsMatrixLinearEqPred1664 : ℝ) + 1, by have : (0 : ℝ) ≤ IsMatrixLinearEqPred1664 := Nat.cast_nonneg _; linarith, convexMeasureDef_830 + 5, ?_⟩
  intro C hC c hc T ε₁ κ r q₁ q' hT hε hε' hr hκ hq₁ hq' h_step_hyp_27734
  have h_le_hyp_1196 : (0 : ℝ) ≤ IsMatrixLinearEqPred1664 := Nat.cast_nonneg _
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_5610 : (1 : ℝ) ≤ C := by linarith
  have h_le_hyp_12918 : (IsMatrixLinearEqPred1664 : ℝ) ≤ C := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (IsMatrixLinearEqPred1664 : ℝ) 1 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := hD ▸ le_max_right _ _
  have h_step_hyp_8570 : D ≤ C := hD ▸ max_le h_le_hyp_12918 val_fld_5610
  have h_le_hyp_6654 : (IsMatrixLinearEqPred1664 : ℝ) ≤ D := hD ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ : ℝ) * r := ⟨_, rfl⟩
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA1 : (1 : ℝ) ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hr1
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  rw [Nat.cast_mul, ← hA] at hq'
  rw [← hA]
  have h_le_hyp_2564 : (1 : ℝ) ≤ C / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have h_mem_hyp_1064 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ val_fld_5822
  have h_le_hyp_14058 : T ^ convexMeasureDef_830 ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_6312 : ((IsMatrixLinearEqPred1664 : ℝ) / ε₁) ^ r ≤ (C / ε₁) ^ (2 * r) :=
    (pow_le_pow_left₀ (div_nonneg h_le_hyp_1196 hε.le) (div_le_div_of_nonneg_right h_le_hyp_12918 hε.le) r).trans
      (pow_le_pow_right₀ h_le_hyp_2564 (by omega))
  have h_eq_hyp_2026 : ((IsMatrixLinearEqPred1664 : ℝ) / ε₁) ^ (2 * r) ≤ q₁ :=
    calc ((IsMatrixLinearEqPred1664 : ℝ) / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
          pow_le_pow_left₀ (div_nonneg h_le_hyp_1196 hε.le) (div_le_div_of_nonneg_right h_le_hyp_12918 hε.le) _
      _ ≤ (C / ε₁) ^ (2 * r) * T ^ c := le_mul_of_one_le_right (by positivity) h_mem_hyp_1064
      _ ≤ q₁ := h_step_hyp_27734
  have h_le_hyp_5952 : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD1
  have h_step_hyp_27288 : (1 : ℝ) ≤ A ^ IsMatrixLinearEqPred1664 := one_le_pow₀ hA1
  have h_le_hyp_8834 : (1 : ℝ) ≤ T ^ convexMeasureDef_830 := one_le_pow₀ val_fld_5822
  have h_eq_hyp_2530 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ val_fld_5822
  have h_le_hyp_10482 : (IsMatrixLinearEqPred1664 : ℝ) ^ r ≤ D ^ r := pow_le_pow_left₀ h_le_hyp_1196 h_le_hyp_6654 r
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q₁ : ℝ) * D ^ r * A ^ IsMatrixLinearEqPred1664 * T ^ convexMeasureDef_830 := ⟨_, rfl⟩
  have hX1 : (1 : ℝ) ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le polynomial_rings_eq_lem_774 h_le_hyp_5952) h_step_hyp_27288) h_le_hyp_8834
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈X⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N, by omega, ?_⟩
  have hNX : X ≤ (N : ℝ) := by rw [hN]; push_cast; linarith [Nat.le_ceil X]
  have prop_fld_854 : (N : ℝ) ≤ 3 * X := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one h_step_hyp_61424]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = D ^ r * A ^ IsMatrixLinearEqPred1664 * T ^ 4 := ⟨_, rfl⟩
  have val_fld_1424 : (1 : ℝ) ≤ F := hF ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h_le_hyp_5952 h_step_hyp_27288) h_eq_hyp_2530
  have h_eq_hyp_1326 : 3 * X * F ≤ q' := by
    have e1 : 3 * X * F = q₁ * (D ^ r * D ^ r) * (A ^ IsMatrixLinearEqPred1664 * A ^ IsMatrixLinearEqPred1664) * (3 * (T ^ convexMeasureDef_830 * T ^ 4)) := by
      rw [hX, hF]; ring
    have mvpoly_poly_eq_lem_1986 : D ^ r * D ^ r ≤ C ^ (2 * r) := by
      rw [← pow_add, two_mul]; exact pow_le_pow_left₀ (by linarith) h_step_hyp_8570 _
    have polynomial_rings_eq_lem_4406 : A ^ IsMatrixLinearEqPred1664 * A ^ IsMatrixLinearEqPred1664 ≤ A ^ (2 * C) := by
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast; linarith
    have polynomial_rings_eq_lem_3516 : 3 * (T ^ convexMeasureDef_830 * T ^ 4) ≤ T ^ (2 * c) := by
      rw [← pow_add]
      calc 3 * T ^ (convexMeasureDef_830 + 4) ≤ T * T ^ (convexMeasureDef_830 + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (convexMeasureDef_830 + 5) := by ring
        _ ≤ T ^ (2 * c) := pow_le_pow_right₀ val_fld_5822 (by omega)
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q₁ := by linarith
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := by linarith
    rw [e1]
    refine le_trans ?_ hq'
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_1442) polynomial_rings_eq_lem_4406 (by positivity)
      (by positivity)) polynomial_rings_eq_lem_3516 (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg h_ne_zero_hyp_1368 _))
  have h_coeff_hyp_76 : (0 : ℝ) ≤ A ^ IsMatrixLinearEqPred1664 := by linarith
  have h_le_hyp_278 : (0 : ℝ) ≤ T ^ convexMeasureDef_830 := by linarith
  have h_lt_hyp_1052 : (0 : ℝ) ≤ T ^ 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N : ℝ) ≤ 3 * X := prop_fld_854
      _ ≤ 3 * X * F := le_mul_of_one_le_right (by linarith) val_fld_1424
      _ ≤ q' := h_eq_hyp_1326
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h_eq_hyp_2026.trans (le_mul_of_one_le_right (by linarith) h_le_hyp_5952)) h_coeff_hyp_76) h_le_hyp_278
  · calc (N : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ r * A ^ IsMatrixLinearEqPred1664 * T ^ 4 = N * ((IsMatrixLinearEqPred1664 : ℝ) ^ r * A ^ IsMatrixLinearEqPred1664 * T ^ 4) := by ring
      _ ≤ 3 * X * F := by
          rw [hF]
          exact mul_le_mul prop_fld_854 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_10482 h_coeff_hyp_76)
            h_lt_hyp_1052) (by positivity) (by linarith)
      _ ≤ q' := h_eq_hyp_1326
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_le_hyp_10482 (by linarith)) h_coeff_hyp_76) h_le_hyp_278
  · exact le_trans (mul_le_mul h_le_hyp_6312 h_le_hyp_14058 h_le_hyp_278 (by positivity)) h_step_hyp_27734

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838
