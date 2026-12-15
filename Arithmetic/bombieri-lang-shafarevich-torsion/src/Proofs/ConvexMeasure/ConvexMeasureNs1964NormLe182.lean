import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1964

private lemma norm_le_lem_182 {N : ℕ} (c : ℂ) (V : Space2 N) : matrixNormSumDef (c • V) = ‖c‖ ^ 2 * matrixNormSumDef V := by
  unfold matrixNormSumDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma norm_eq_lem_150 {N : ℕ} (y V : Space2 N) (c : ℂ) :
    matrixNormDef y (c • V) = ‖c‖ ^ 2 * matrixNormDef y V := by
  unfold matrixNormDef
  rw [norm_le_lem_182, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma tensor_liouville_lt_lem_26 {N : ℕ} {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa using Function.ne_iff.mp hy
  unfold matrixNormSumDef
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma cont_eq_lem_376 {N : ℕ} {A : Set ℂ} {y V : ℂ → Space2 N} (hy : ContinuousOn y A)
    (hV : ContinuousOn V A) (h0 : ∀ z ∈ A, y z ≠ 0) :
    ContinuousOn (fun z => matrixNormDef (y z) (V z)) A := by
  have hn : ∀ {W : ℂ → Space2 N}, ContinuousOn W A → ContinuousOn (fun z => matrixNormSumDef (W z)) A := by
    intro W hW
    unfold matrixNormSumDef
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hW).norm.pow 2
  have hd : ContinuousOn (fun z => star (y z) ⬝ᵥ V z) A := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn hy).star).mul ((continuous_apply i).comp_continuousOn hV)
  unfold matrixNormDef
  refine ContinuousOn.div (((hn hy).mul (hn hV)).sub (hd.norm.pow 2)) ((hn hy).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (tensor_liouville_lt_lem_26 (h0 z hz)).ne'

theorem diff_on_diff_deriv_le_lem_2 {N : ℕ} {S : Set (Space2 N)} (hS : 0 ∉ S) {X : ℂ → Space2 N}
    (hX : DifferentiableOn ℂ X (ball 0 1)) (h_mem_hyp_1612 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {M : ℝ} (hM : 0 < M)
    (h_eq_hyp_6070 : 64 * M ^ 2 ≤ matrixNormDef (X 0) (deriv X 0)) :
    ∃ g : ℂ → Space2 N, DifferentiableOn ℂ g (ball 0 M) ∧ (∀ z ∈ ball (0 : ℂ) M, g z ∈ S) ∧
      matrixNormDef (g 0) (deriv g 0) = 1 ∧ ∀ z ∈ ball (0 : ℂ) M, matrixNormDef (g z) (deriv g z) ≤ 16 := by
  classical
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : ℂ → Space2 N, Y = fun z => X (z / 2) := ⟨_, rfl⟩
  have h_le_hyp_1738 : ∀ z ∈ ball (0 : ℂ) 2, z / 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_div] at hz ⊢
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have h_mem_hyp_274 : ∀ z ∈ ball (0 : ℂ) 2, Y z ∈ S := fun z hz => by rw [h_step_hyp_54166]; exact h_mem_hyp_1612 _ (h_le_hyp_1738 z hz)
  have h_mem_hyp_2608 : ∀ z ∈ ball (0 : ℂ) 2, Y z ≠ 0 := fun z hz h => hS (h ▸ h_mem_hyp_274 z hz)
  have h_tot_deg_le_hyp_96 : ∀ z ∈ ball (0 : ℂ) 2, HasDerivAt Y ((1 / 2 : ℂ) • deriv X (z / 2)) z := by
    intro z hz
    have h1 : HasDerivAt X (deriv X (z / 2)) (z / 2) :=
      (hX.differentiableAt (isOpen_ball.mem_nhds (h_le_hyp_1738 z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℂ)
    rw [h_step_hyp_54166]
    exact h1.scomp z h2
  have h_diff_on_diff_hyp_18 : DifferentiableOn ℂ Y (ball 0 2) := fun z hz =>
    (h_tot_deg_le_hyp_96 z hz).differentiableAt.differentiableWithinAt
  have h_diff_on_diff_hyp_38 : DifferentiableOn ℂ (deriv Y) (ball 0 2) := h_diff_on_diff_hyp_18.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  set k : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) ^ 2 * matrixNormDef (Y z) (deriv Y z) with h_step_hyp_5224
  have hk : ContinuousOn k (closedBall 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact cont_eq_lem_376 (h_diff_on_diff_hyp_18.continuousOn.mono hsub) (h_diff_on_diff_hyp_38.continuousOn.mono hsub)
      fun z hz => h_mem_hyp_2608 z (hsub hz)
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hk
  have core_arithmetic_exists_lem_758 : k 0 = (1 / 4) * matrixNormDef (X 0) (deriv X 0) := by
    have h := (h_tot_deg_le_hyp_96 0 (mem_ball_self (by norm_num))).deriv
    have h_step_hyp_37702 : Y 0 = X 0 := by rw [h_step_hyp_54166]; simp
    simp only [h_step_hyp_5224]
    rw [h, norm_eq_lem_150, h_step_hyp_37702, zero_div]
    norm_num
  set CombinatoricsGraphNs978 := k z₀ with h_step_hyp_480
  have h_le_hyp_12212 : 16 * M ^ 2 ≤ CombinatoricsGraphNs978 := by
    have : k 0 ≤ k z₀ := hmax (mem_closedBall_self zero_le_one)
    rw [core_arithmetic_exists_lem_758] at this
    nlinarith
  have h_lt_hyp_2226 : 0 < CombinatoricsGraphNs978 := by nlinarith
  have h_norm_le_hyp_110 : ‖z₀‖ ≤ 1 := by simpa using hz₀
  have h_norm_lt_hyp_76 : ‖z₀‖ < 1 := by
    rcases h_norm_le_hyp_110.lt_or_eq with h | h
    · exact h
    · exfalso
      have : CombinatoricsGraphNs978 = 0 := by simp [h_step_hyp_480, h_step_hyp_5224, h]
      linarith
  set a : ℝ := 1 - ‖z₀‖ ^ 2 with ha
  have h_card_lt_hyp_24 : 0 < a := by nlinarith [norm_nonneg z₀]
  have matrix_linear_eq_lem_2406 : a ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  set F₀ := matrixNormDef (Y z₀) (deriv Y z₀) with hF₀
  have h_step_hyp_6774 : CombinatoricsGraphNs978 = a ^ 2 * F₀ := rfl
  set μ := Real.sqrt CombinatoricsGraphNs978 with hμ
  have h_lt_hyp_1674 : 0 < μ := Real.sqrt_pos.2 h_lt_hyp_2226
  have h_step_hyp_39348 : μ ^ 2 = CombinatoricsGraphNs978 := Real.sq_sqrt h_lt_hyp_2226.le
  have h_le_hyp_694 : 4 * M ≤ μ := Real.le_sqrt_of_sq_le (by nlinarith)
  set ρ : ℝ := a / μ with hρ
  have h_lt_hyp_184 : 0 < ρ := div_pos h_card_lt_hyp_24 h_lt_hyp_1674
  have h_step_hyp_42150 : ρ ^ 2 * CombinatoricsGraphNs978 = a ^ 2 := by
    rw [hρ, div_pow, h_step_hyp_39348]; field_simp
  obtain ⟨g, h_step_hyp_50890⟩ : ∃ g : ℂ → Space2 N, g = fun w => Y (z₀ + (ρ : ℂ) * w) := ⟨_, rfl⟩
  have matrix_linear_exists_lem_288 : ∀ w ∈ ball (0 : ℂ) M, ‖z₀ + (ρ : ℂ) * w‖ < 1 ∧ a / 4 ≤ 1 - ‖z₀ + (ρ : ℂ) * w‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M := by simpa using hw
    have h_weighted_homog_hyp : ‖(ρ : ℂ) * w‖ < a / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_lt_hyp_184.le]
      have : ρ * ‖w‖ < ρ * (μ / 4) := mul_lt_mul_of_pos_left (by linarith) h_lt_hyp_184
      calc ρ * ‖w‖ < ρ * (μ / 4) := this
        _ = a / 4 := by rw [hρ]; field_simp
    have h_eq_hyp_6180 := norm_add_le z₀ ((ρ : ℂ) * w)
    set t := ‖z₀ + (ρ : ℂ) * w‖
    have matrix_linear_exists_lem_1318 : 0 ≤ t := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have hgmem : ∀ w ∈ ball (0 : ℂ) M, z₀ + (ρ : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    intro w hw
    have := (matrix_linear_exists_lem_288 w hw).1
    simp only [mem_ball, dist_zero_right]
    linarith
  have hgd : ∀ w ∈ ball (0 : ℂ) M, HasDerivAt g ((ρ : ℂ) • deriv Y (z₀ + (ρ : ℂ) * w)) w := by
    intro w hw
    have h1 : HasDerivAt Y (deriv Y (z₀ + (ρ : ℂ) * w)) (z₀ + (ρ : ℂ) * w) :=
      (h_diff_on_diff_hyp_18.differentiableAt (isOpen_ball.mem_nhds (hgmem w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => z₀ + (ρ : ℂ) * w) (ρ : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (ρ : ℂ)).const_add z₀
    rw [h_step_hyp_50890]
    exact h1.scomp w h2
  have h_step_hyp_43902 : ∀ w ∈ ball (0 : ℂ) M,
      matrixNormDef (g w) (deriv g w) = ρ ^ 2 * matrixNormDef (Y (z₀ + (ρ : ℂ) * w)) (deriv Y (z₀ + (ρ : ℂ) * w)) := by
    intro w hw
    rw [(hgd w hw).deriv, norm_eq_lem_150, Complex.norm_real, Real.norm_of_nonneg h_lt_hyp_184.le, h_step_hyp_50890]
  have h_mem_hyp_1294 : (0 : ℂ) ∈ ball (0 : ℂ) M := mem_ball_self hM
  refine ⟨g, fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => by rw [h_step_hyp_50890]; exact h_mem_hyp_274 _ (hgmem w hw), ?_, ?_⟩
  · rw [h_step_hyp_43902 0 h_mem_hyp_1294]
    simp only [mul_zero, add_zero]
    rw [← hF₀]
    have h3 : ρ ^ 2 * F₀ * CombinatoricsGraphNs978 = 1 * CombinatoricsGraphNs978 := by
      calc ρ ^ 2 * F₀ * CombinatoricsGraphNs978 = (ρ ^ 2 * CombinatoricsGraphNs978) * F₀ := by ring
        _ = a ^ 2 * F₀ := by rw [h_step_hyp_42150]
        _ = 1 * CombinatoricsGraphNs978 := by rw [h_step_hyp_6774, one_mul]
    exact mul_right_cancel₀ h_lt_hyp_2226.ne' h3
  · intro w hw
    rw [h_step_hyp_43902 w hw]
    obtain ⟨matrix_linear_eq_lem_13028, hza⟩ := matrix_linear_exists_lem_288 w hw
    set z := z₀ + (ρ : ℂ) * w
    set F := matrixNormDef (Y z) (deriv Y z)
    have h_step_hyp_56120 : (1 - ‖z‖ ^ 2) ^ 2 * F ≤ CombinatoricsGraphNs978 := hmax (by simpa using matrix_linear_eq_lem_13028.le)
    have hb : a ^ 2 / 16 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      have h4 : 0 ≤ a / 4 := by positivity
      have := pow_le_pow_left₀ h4 hza 2
      linarith [show (a / 4) ^ 2 = a ^ 2 / 16 by ring]
    rcases le_or_gt F 0 with hF | hF
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hF]
    · have h1 : a ^ 2 * F ≤ 16 * CombinatoricsGraphNs978 := by
        have := mul_le_mul_of_nonneg_right hb hF.le
        linarith
      have h2 : ρ ^ 2 * F * CombinatoricsGraphNs978 ≤ 16 * CombinatoricsGraphNs978 := by
        calc ρ ^ 2 * F * CombinatoricsGraphNs978 = (ρ ^ 2 * CombinatoricsGraphNs978) * F := by ring
          _ = a ^ 2 * F := by rw [h_step_hyp_42150]
          _ ≤ 16 * CombinatoricsGraphNs978 := h1
      exact le_of_mul_le_mul_right (by linarith) h_lt_hyp_2226

end Arithmetic2.Hyperbolic.ConvexMeasureNs1964
