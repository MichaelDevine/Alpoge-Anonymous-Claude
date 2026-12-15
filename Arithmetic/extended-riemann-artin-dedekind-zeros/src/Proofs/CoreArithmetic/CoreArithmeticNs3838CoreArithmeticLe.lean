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

theorem core_arithmetic_le_lem_6618 (IsMatrixLinearExistsPred540 IsMatrixLinearEqPred1664 : ℕ) (C₁ : ℝ) : ∃ C₀ : ℝ, ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (sc : CoreArithmeticNs3364) (Θ : ℝ) (r : ℕ) (ε₁ o M a : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → 1 ≤ r → 0 < ε₁ → 0 ≤ o → 0 ≤ M →
    0 ≤ a → a ≤ 1 →
    a * ((IsMatrixLinearExistsPred540 : ℝ) * ((IsMatrixLinearEqPred1664 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + ConvexMeasureNs1482.tendstoDef sc 5 + 0 + (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) +
        ConvexMeasureNs1482.tendstoDef sc 7) * √M) + 2 * 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ConvexMeasureNs1482.tendstoDef sc 9) * √M := by
  refine ⟨(IsMatrixLinearExistsPred540 : ℝ) * IsMatrixLinearEqPred1664 + (IsMatrixLinearExistsPred540 : ℝ) * |C₁|, (3 * IsMatrixLinearExistsPred540 + 1) ^ 19683, ?_⟩
  intro C hC c hc sc Θ r ε₁ o M a hΘ hT hr hε ho hM ha0 polynomial_rings_lt_lem_106
  have h_le_hyp_1196 : (0 : ℝ) ≤ IsMatrixLinearExistsPred540 := Nat.cast_nonneg _
  have h_step_hyp_23234 : (0 : ℝ) ≤ IsMatrixLinearEqPred1664 := Nat.cast_nonneg _
  have val_fld_5594 : 0 ≤ C := le_trans (by positivity) hC
  have h_card_hyp_30 : (((3 * IsMatrixLinearExistsPred540 + 1) ^ 19683 : ℕ) : ℝ) ≤ sc.T := by
    have h1 : (3 * IsMatrixLinearExistsPred540 + 1) ^ 19683 ≤ c := hc
    have h2 : c < 100 ^ c := by
      first
        | exact Nat.lt_pow_self (by norm_num)
        | exact Nat.lt_pow_self (by norm_num) c
    have h3 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
    calc (((3 * IsMatrixLinearExistsPred540 + 1) ^ 19683 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      _ ≤ ((100 ^ c : ℕ) : ℝ) := by exact_mod_cast h2.le
      _ = (100 : ℝ) ^ c := by norm_cast
      _ ≤ Θ ^ c := h3
      _ ≤ sc.T := hT
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_sum_hyp_8 : ∀ k : ℕ, ConvexMeasureNs1482.tendstoDef sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun k => rfl
  have hmono : ∀ x y : ℝ, x ≤ y → sc.T ^ x ≤ sc.T ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 h
  have matrix_linear_eq_lem_8308 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_sum_hyp_8]; exact hmono _ _ (by norm_num)
  have h_eq_hyp_5750 : ConvexMeasureNs1482.tendstoDef sc 7 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_sum_hyp_8]; exact hmono _ _ (by norm_num)
  have h_step_hyp_17808 : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2187 : ℝ)) := hmono _ _ (by norm_num)
  have hs0 : 0 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have hy0 : 0 ≤ sc.T ^ ((8 : ℝ) / 19683) := Real.rpow_nonneg val_fld_2864.le _
  have hy : (3 * (IsMatrixLinearExistsPred540 : ℝ) + 1) ≤ sc.T ^ ((8 : ℝ) / 19683) := by
    have deriv_coeff_nat_deg_le_lem_6 : (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast val_fld_2864.le,
        show (8 : ℝ) / 19683 * ((19683 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (3 * (IsMatrixLinearExistsPred540 : ℝ) + 1) ^ (19683 : ℕ) ≤ (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) := by
      rw [deriv_coeff_nat_deg_le_lem_6]
      calc (3 * (IsMatrixLinearExistsPred540 : ℝ) + 1) ^ (19683 : ℕ) = (((3 * IsMatrixLinearExistsPred540 + 1) ^ 19683 : ℕ) : ℝ) := by norm_cast
        _ ≤ sc.T := h_card_hyp_30
        _ ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ val_fld_5822 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hle
  have h_exp_hyp_112 : ConvexMeasureNs1482.tendstoDef sc 9 = sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_sum_hyp_8, ← Real.rpow_add val_fld_2864]
    congr 1
    norm_num
  have hE : (IsMatrixLinearExistsPred540 : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + ConvexMeasureNs1482.tendstoDef sc 7) ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    calc (IsMatrixLinearExistsPred540 : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + ConvexMeasureNs1482.tendstoDef sc 7)
        ≤ (IsMatrixLinearExistsPred540 : ℝ) * (3 * sc.T ^ (-(1 / 2187 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_1196
      _ ≤ (3 * (IsMatrixLinearExistsPred540 : ℝ) + 1) * sc.T ^ (-(1 / 2187 : ℝ)) := by nlinarith
      _ ≤ sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) :=
          mul_le_mul_of_nonneg_right hy hs0
      _ = ConvexMeasureNs1482.tendstoDef sc 9 := h_exp_hyp_112.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) ^ 3 * √ε₁ := by positivity
  have hB : (0 : ℝ) ≤ (r : ℝ) ^ 2 * o := by positivity
  have h1 : (IsMatrixLinearExistsPred540 : ℝ) * IsMatrixLinearEqPred1664 * ((r : ℝ) ^ 3 * √ε₁) ≤ C * ((r : ℝ) ^ 3 * √ε₁) :=
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hC) hA
  have h2 : (IsMatrixLinearExistsPred540 : ℝ) * C₁ * ((r : ℝ) ^ 2 * o) ≤ C * ((r : ℝ) ^ 2 * o) := by
    have hc1 : (IsMatrixLinearExistsPred540 : ℝ) * C₁ ≤ C := by
      have : (IsMatrixLinearExistsPred540 : ℝ) * C₁ ≤ (IsMatrixLinearExistsPred540 : ℝ) * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self _) h_le_hyp_1196
      have : (0 : ℝ) ≤ (IsMatrixLinearExistsPred540 : ℝ) * IsMatrixLinearEqPred1664 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hc1 hB
  have h_eq_hyp_9408 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by rw [h_sum_hyp_8]; exact Real.rpow_nonneg val_fld_2864.le _
  have hY : (IsMatrixLinearExistsPred540 : ℝ) * ((IsMatrixLinearEqPred1664 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + ConvexMeasureNs1482.tendstoDef sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + ConvexMeasureNs1482.tendstoDef sc 7) ≤
      C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ConvexMeasureNs1482.tendstoDef sc 9 := by
    nlinarith [h1, h2, hE]
  have hR : 0 ≤ C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ConvexMeasureNs1482.tendstoDef sc 9 := by
    have : 0 ≤ C * ((r : ℝ) ^ 3 * √ε₁) := mul_nonneg val_fld_5594 hA
    have : 0 ≤ C * ((r : ℝ) ^ 2 * o) := mul_nonneg val_fld_5594 hB
    nlinarith
  have h_step_hyp_40234 : 0 ≤ √M := Real.sqrt_nonneg _
  have h_step_hyp_10654 := mul_le_mul_of_nonneg_right hY h_step_hyp_40234
  have h_step_hyp_16080 : 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + ConvexMeasureNs1482.tendstoDef sc 9) * √M := mul_nonneg hR h_step_hyp_40234
  rcases le_or_gt 0 ((IsMatrixLinearExistsPred540 : ℝ) * ((IsMatrixLinearEqPred1664 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + ConvexMeasureNs1482.tendstoDef sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + ConvexMeasureNs1482.tendstoDef sc 7) * √M) with h | h
  · have := mul_le_of_le_one_left h polynomial_rings_lt_lem_106
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha0 h.le
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838
