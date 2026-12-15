module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs2038AbsLe340
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2038CombinatoricsGraph1522
public import Proofs.CoreArithmetic.CoreArithmeticNs4016CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs642ConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem core_arithmetic_prop_of_exp_lem_4 {r : ℕ} {η : ℝ} (hη : 0 < η) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (IsCoreArithmeticLtPred46 r g l).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) := by
  refine ⟨fun k i j hij => ?_, fun j k => abs_le_lem_340 r g l j k, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · show IsCoreArithmeticLtPred46 r g l j k ≤ IsCoreArithmeticLtPred46 r g l i k
    unfold IsCoreArithmeticLtPred46
    by_cases h1 : j < g k
    · have h2 : i < g k := lt_of_le_of_lt hij h1
      rw [if_pos h1, if_pos h2]
      apply Real.toNNReal_le_toNNReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have h_step_hyp_62116 : max 0 ((l : ℝ) + i + 1 - g k) ≤ max 0 ((l : ℝ) + j + 1 - g k) :=
        max_le_max le_rfl (by linarith)
      linarith
    · rw [if_neg h1]
      exact zero_le
  · show IsCoreArithmeticLtPred46 r g l j k = 0
    unfold IsCoreArithmeticLtPred46
    split_ifs
    · rw [Real.toNNReal_eq_zero]
      have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have h_step_hyp_62116 := le_max_left 0 ((l : ℝ) + j + 1 - g k)
      exact div_nonpos_iff.2 (Or.inr ⟨by linarith, Nat.cast_nonneg r⟩)
    · rfl
  · have h_mem_hyp_4124 : j < g k := by
      by_contra h_mem_hyp_4124
      apply coeff_ne_zero_of_val_lem
      unfold IsCoreArithmeticLtPred46
      rw [if_neg h_mem_hyp_4124]
    have hgk : g k ≠ 0 := by omega
    obtain ⟨hlo, hhi⟩ := hg k hgk
    have core_arithmetic_exists_lem_758 : 0 ≤ k := by
      by_contra hk
      push_neg at hk
      have h_eq_hyp_3694 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hk) hη
      have := Real.exp_lt_exp.2 h_eq_hyp_3694
      rw [Real.exp_zero] at this
      linarith
    refine ⟨core_arithmetic_exists_lem_758, ?_⟩
    have diff_on_diff_exists_lem_8 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      have := Real.log_le_log (Real.exp_pos _) hhi
      rwa [Real.log_exp] at this
    have h_log_le_hyp_496 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have artin_galois_exists_lem_838 : (k : ℝ) < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    unfold TensorLiouvilleNs168.logDef_38
    exact Int.cast_lt.mp (lt_of_lt_of_le artin_galois_exists_lem_838 (Int.le_ceil _))

theorem core_arithmetic_eq_lem_19824 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2))
      (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    coreArithmeticDef_414 (coreArithmeticDef_994 q₁ Y.y) ≤ C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
  obtain ⟨h_step_hyp_17068, hce⟩ := combinatorics_graph_eq_lem_778 hH
  refine ⟨h_step_hyp_17068, 12, fun ce h_le_hyp_2610 => ?_⟩
  obtain ⟨c₀, hc⟩ := hce ce h_le_hyp_2610
  refine ⟨c₀, fun c hc₀ => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  obtain ⟨ζ, hζ, hN⟩ := hc c hc₀ Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.prime_val_lt_lem_2.prop_fld_1688
  have h_le_hyp_6070 : η ≤ 1 / 50 := le_trans H.prop_fld_1322 (by norm_num)
  have hrn : r ≤ sc.n := by exact_mod_cast H.r_le
  have hs0 : 0 ≤ Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : towerBound → Box fun _ : σ₀ × Fin (r + 1) => q, MatrixLinearNs1134 X
  · obtain ⟨X, hX⟩ := hex
    rw [matrix_linear_exists_lem_1344 _ X hX]
    have h1 := CoreArithmeticNs4016.core_arithmetic_le_lem_6364 ((coreArithmeticDef_994 q₁ Y.y).Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X)
    have h2 := hN X hX
    have h3 := ConvexMeasureNs642.card_le_of_zmod_lem_30 hT hh H.val_fld_6058 h_le_hyp_6070 hrn
      (fun α => core_arithmetic_prop_of_exp_lem_4 H.val_fld_6058 (g α.1) (H.depth.2 α.1) α.2) ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 9 ≤ 1 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_le_one_of_one_le_of_nonpos hT (by rw [neg_nonpos]; positivity)
    have hcM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ ((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1)) := by
      have : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have h_step_hyp_40234 := Real.sqrt_le_sqrt hcM
    have h_sqrt_card_eq_hyp_2 : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
    have h5 : (10 * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) ≤
        11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
      have core_arithmetic_eq_lem_23628 : 10 * e + ConvexMeasureNs1482.tendstoDef sc 9 ≤ 11 := by linarith [H.tot_deg_le_lem_36]
      calc (10 * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
          ≤ 11 * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 h_sqrt_card_eq_hyp_2
        _ ≤ 11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by linarith
    linarith
  · have h0 : coreArithmeticDef_414 (coreArithmeticDef_994 q₁ Y.y) = 0 := by
      unfold coreArithmeticDef_414
      rw [dif_neg hex]
    rw [h0]
    positivity

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs2038
