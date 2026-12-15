module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs2038AbsLe340

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_prop_lem_672 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2))
      (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    WittSubspaceNs42 (coreArithmeticDef_994 q₁ Y.y) (10 * R + Θ ^ C) (10 * (D + sc.T ^ c)) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 5, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : sc.T ≠ 0 := ne_of_gt (by linarith)
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_eq_hyp_7168 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hy.step.pow_le
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using h_eq_hyp_7168 1 hc1
  have h_le_hyp_7448 : Θ ^ 4 ≤ sc.T := h_eq_hyp_7168 4 (by omega)
  have h_mem_hyp_1064 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ val_fld_5822 hk
  have hh : sc.T ≤ h := by
    have := hy.prime_val_lt_lem_2.prop_fld_1688
    exact (by simpa using h_mem_hyp_1064 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by linarith
  have h_mem_hyp_2814 : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := by linarith
  have val_fld_5458 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (h_eq_hyp_7168 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have h_ne_zero_hyp_2010 : (10 : ℝ) ^ 10 ≤ sc.T := by norm_num at val_fld_5458 ⊢; linarith
  have h_step_hyp_26376 : sc.T * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hh (by linarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 300 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 300 with prop_fld_1140
  have h_eq_hyp_5220 : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h_step_hyp_53286 : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_46916 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_le_hyp_10266 : δ' ≤ 1 := by rw [prop_fld_1140]; linarith
  have prop_fld_1244 : 0 ≤ δ' := by rw [prop_fld_1140]; positivity
  have h_le_hyp_6138 : 300 * sc.T ≤ h * sc.T := by nlinarith
  have h_le_hyp_1786 : (300 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by linarith) h_le_hyp_6138 8
  have h_le_hyp_8270 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ h_le_hyp_4734 (by norm_num)
  have h_lt_hyp_26 : (300 * sc.T) ^ 8 ≤ S := h_le_hyp_1786.trans h_le_hyp_8270
  have h_card_lt_hyp : ConvexMeasureStruct30 S S₁ δ' := by
    refine ⟨?_, ?_, ?_, h_lt_hyp_26, ?_, h_le_hyp_10266, ?_⟩
    · have : h * sc.T ≤ (h * sc.T) ^ 9 := le_self_pow₀ h_le_hyp_4734 (by norm_num)
      linarith
    · rw [hS₁]; norm_num at h_ne_zero_hyp_2010 ⊢; linarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      exact (le_self_pow₀ h1 (by norm_num)).trans h_lt_hyp_26
    · rw [hS₁, prop_fld_1140, one_div, mul_inv]
      have : (300 : ℝ)⁻¹ * sc.T⁻¹ ≤ (300 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_step_hyp_53286 (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ h_le_hyp_4734 (by omega)).trans hy.prime_val_lt_lem_2.prop_fld_1558
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_hyp_4088 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  have h_le_hyp_7446 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_le_hyp_2766 : (q₁ : ℝ) ≤ q := by nlinarith [hy.val_fld_4388]
  have hlq : Real.log q ≤ Θ := hy.log_le_fld_12
  have h_log_lt_hyp_62 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_log_le_hyp_778 : Real.log q₁ ≤ Real.log q := Real.log_le_log (by linarith) h_le_hyp_2766
  have h_log_le_hyp_860 : 0 ≤ Real.log q₁ := Real.log_nonneg h_le_hyp_4088
  have hM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hy.step.names
  have prod_prop_lem : Real.log ((∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) * ∏ _α : σ₀ × Fin (r + 1), (q₁ : ℝ)) ≤
      (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
      mul_le_mul hM hlq h_log_lt_hyp_62 (by linarith)
    have h2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Θ * Θ :=
      mul_le_mul hM (h_log_le_hyp_778.trans hlq) h_log_le_hyp_860 (by linarith)
    nlinarith
  have hθ : (((1 / 10 : ℝ≥0)) : ℝ) = 1 / 10 := by norm_num
  have h_step_hyp_48100 : (((10 : ℝ≥0)) : ℝ) = 10 := by norm_num
  have diff_on_diff_exists_lem_8 : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [prop_fld_1140]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [prop_fld_1140, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 300) ≥ sc.T ^ 3 * (sc.T⁻¹ / 300) := by
        have : sc.T⁻¹ / 300 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 300 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 300) = sc.T * sc.T / 300 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by
        have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
          refine le_trans ?_ hy.step.hT
          exact Real.log_le_log (by linarith) (by nlinarith)
        linarith
  have hK : 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤
      1300 * Θ ^ 2 := by
    rw [hθ]
    have h1 : 0 ≤ 420 * Θ := by linarith
    have h2 : 420 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 420 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 100 * ((1 : ℝ) / 10 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        420 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    nlinarith
  have h_le_hyp_2356 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_5096 : Θ ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_7886 : 10000 * Θ ^ 2 ≤ Θ ^ 4 := by
    have : Θ ^ 4 = Θ ^ 2 * Θ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_le_hyp_2356 (by positivity)
  have h_le_hyp_2042 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_le_hyp_3244 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 5 := by
    have : Θ ^ 5 = Θ ^ 2 * Θ ^ 3 := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left h_le_hyp_2042 (by positivity)
  have hR : R ≤ Θ := hy.combinatorics_graph_iff_lem_524
  have hRS : R ≤ S₁ := by rw [hS₁]; linarith
  have hRK : R + 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤ S₁ := by
    rw [hS₁]; linarith
  have hD0 : D ≤ h * sc.T := hy.prop_fld_2054
  have val_fld_6406 : (10 : ℝ) ^ 20 ≤ sc.T ^ 2 := by
    calc (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 := by norm_num
      _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) h_ne_zero_hyp_2010 2
  have hX : (10 : ℝ) ^ 20 ≤ h * sc.T := by nlinarith
  have h_mem_hyp_2646 : Real.log S ≤ 9 * sc.T := by
    have : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    linarith
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact one_le_pow₀ h_le_hyp_4734
  have h_ne_zero_hyp_1368 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) (Real.log_nonneg hS1)
  have hA : S₁ ^ 6 * Real.log S ≤ 9 * 300 ^ 6 * sc.T ^ 7 := by
    have core_arithmetic_eq_lem_23628 : 0 ≤ S₁ ^ 6 := by positivity
    calc S₁ ^ 6 * Real.log S ≤ S₁ ^ 6 * (9 * sc.T) := mul_le_mul_of_nonneg_left h_mem_hyp_2646 core_arithmetic_eq_lem_23628
      _ = 9 * 300 ^ 6 * sc.T ^ 7 := by rw [hS₁]; ring
  have h_abs_le_hyp_42 : sc.T ^ 7 ≤ (h * sc.T) ^ 4 := by
    have e1 : sc.T ^ 7 ≤ sc.T ^ 8 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have e2 : sc.T ^ 8 = (sc.T * sc.T) ^ 4 := by ring
    have matrix_linear_eq_lem_9940 : (sc.T * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_hyp_26376 4
    linarith
  have hX1 : h * sc.T ≤ (h * sc.T) ^ 4 := le_self_pow₀ h_le_hyp_4734 (by norm_num)
  have h_le_hyp_13834 : (10 : ℝ) ^ 100 ≤ (h * sc.T) ^ 5 := by
    calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (h * sc.T) ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have h_eq_hyp_2772 : 0 ≤ (h * sc.T) ^ 4 := by positivity
  have h_dvd_hyp_166 : S = (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by rw [hS]; ring
  have h_eq_hyp_6070 : (10 : ℝ) ^ 100 * (h * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_le_hyp_13834 h_eq_hyp_2772
  have h_le_hyp_11480 : D + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have h_mem_hyp_3828 : D ≤ S / 10 ^ 9 := by linarith
  have h_step_hyp_35970 := PolynomialRingsNs52.log_prop_of_prod_lem_6 (q := fun _ : σ₀ × Fin (r + 1) => q) h_card_lt_hyp (1 / 10)
    (by rw [hθ, hS₁]; linarith) (fun _ => q₁) (σ := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) prod_prop_lem hRS
    hRK h_mem_hyp_3828 Y.rat
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 h_card_lt_hyp 10 (by rw [h_step_hyp_48100, hS₁]; linarith) hRK h_le_hyp_11480 h_step_hyp_35970
  unfold coreArithmeticDef_994
  refine witt_subspace_prop_lem_1006 polynomial_rings_eq_of_mvpoly_poly_lem_560 ?_ ?_ ?_
  · have matrix_linear_eq_lem_8308 : Θ ^ (5 : ℝ) = Θ ^ 5 := by exact_mod_cast Real.rpow_natCast Θ 5
    rw [h_step_hyp_48100, matrix_linear_eq_lem_8308]; linarith
  · have h_le_hyp_9946 : sc.T ^ 9 ≤ sc.T ^ c := h_mem_hyp_1064 9 (by omega)
    have h_le_hyp_584 : 0 ≤ sc.T ^ 7 := by positivity
    have core_arithmetic_eq_lem_2660 : sc.T ^ 9 = sc.T ^ 7 * sc.T ^ 2 := by ring
    have h_le_hyp_14892 : (10 : ℝ) ^ 20 * sc.T ^ 7 ≤ sc.T ^ 7 * sc.T ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left val_fld_6406 h_le_hyp_584
    rw [h_step_hyp_48100]; linarith
  · rw [h_step_hyp_48100, hθ, prop_fld_1140]
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038
