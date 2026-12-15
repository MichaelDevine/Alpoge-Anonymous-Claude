module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs1596

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (hH : IsExpGaloisExistsPred) : ∀ c' : ℕ, ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ}
    {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → AbelianHeightsNs136} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) → z ≤ h_step_hyp_47426 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.ConvexMeasureNs1206 sc Q (convexMeasureDef_770 h η P α)) := by
  intro c'
  obtain ⟨h_step_hyp_17068, C₀, hs⟩ := log_le_lem_1588 hH
  refine ⟨h_step_hyp_17068, C₀, fun ce hce => ?_⟩
  obtain ⟨cs, hcs⟩ := hs ce hce
  refine ⟨max cs (max c' 2), ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η M z σ P m e hx st hm hP hz he
  have hc1 : cs ≤ max cs (max c' 2) := le_max_left _ _
  have norm_le_lem_26 : c' ≤ max cs (max c' 2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 2 ≤ max cs (max c' 2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have sup := (hcs (w := w) (U := sc.T / 4) hx (MatrixLinearNs1402.mono hx hc1 le_rfl le_rfl st) hm le_rfl).1
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_16180 : x ^ 2 ≤ sc.T := (pow_le_pow_right₀ hx hc3).trans st.prime_val_lt_lem_2.artin_galois_le_lem_1846
  have h_le_hyp_15230 : x ≤ sc.T / 10 := by
    by_contra H
    push_neg at H
    have h1 : sc.T / 10 * (sc.T / 10) < x * x := mul_lt_mul'' H H (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ sc.T by linarith)]
  have hn : (sc.n : ℝ) ≤ sc.T / 10 + 1 := by
    have h1 : (sc.n : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast st.prime_val_lt_lem_2.inj_le_lem_42
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := st.step.ge
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans st.step.pow_le
  have hΘ : Θ ≤ sc.T / 100 := by
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_4388 (show (0 : ℝ) ≤ Θ by linarith)]
  have h_mem_hyp_3464 : h_step_hyp_47426 ≤ sc.T / 100 := st.prop_fld_430.trans hΘ
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hnl : (sc.n : ℝ) * Real.log 2 ≤ (sc.T / 10 + 1) * 0.6931471808 :=
    mul_le_mul hn h_log_eq_hyp_10.le h_ne_zero_hyp_608 (by linarith)
  have h_le_hyp_15378 : (0 : ℝ) ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_608
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans st.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : 0 < h * sc.T := mul_pos (by linarith) (by linarith)
  have h_log_hyp_176 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have h_card_hyp_30 : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c' : ℝ) ≤ ((max cs (max c' 2) : ℕ) : ℝ) := by exact_mod_cast norm_le_lem_26
    nlinarith [st.log_le_fld_56]
  have diff_on_diff_exists_lem_8 : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  refine ⟨fun α => ?_, fun α => ?_, ?_⟩
  · have hp : (h * sc.T) ^ c' ≤ (2 : ℝ) ^ (2 * sc.n) := by
      rw [← Real.log_le_log_iff (pow_pos h_mem_hyp_2814 _) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith)
        (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)]
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · obtain ⟨h1, h2⟩ := he α
    rw [diff_on_diff_exists_lem_8]
    push_cast
    nlinarith
  · intro α Q _ h_step_hyp_9322 h_le_hyp_5894
    obtain ⟨h1, h2⟩ := he α
    have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hlo : Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h_step_hyp_9322)
    have hhi : Real.log Q ≤ Real.log ((2 ^ (e α + 2 * sc.n + e α) : ℕ) : ℝ) :=
      Real.log_le_log h_lt_hyp_742 (by rw [pow_add]; exact_mod_cast h_le_hyp_5894)
    rw [diff_on_diff_exists_lem_8] at hlo hhi
    push_cast at hlo hhi
    exact (sup (P α) (hP α)).1 Q (by nlinarith) (by nlinarith)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.ConvexMeasureNs1596
