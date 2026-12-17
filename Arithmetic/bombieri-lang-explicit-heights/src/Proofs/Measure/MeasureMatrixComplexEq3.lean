import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureMatrixNs52

private lemma aux_eq_lem_2454 {N : ℕ} (c : ℂ) (V : AuxStruct22 N) : aux_sym_1914 (c • V) = ‖c‖ ^ 2 * aux_sym_1914 V := by
  unfold aux_sym_1914
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma norm_eq_of_complex_lem_17 {N : ℕ} (y V : AuxStruct22 N) (c : ℂ) :
    aux_decl_566 y (c • V) = ‖c‖ ^ 2 * aux_decl_566 y V := by
  unfold aux_decl_566
  rw [aux_eq_lem_2454, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma aux_lt_lem_788 {N : ℕ} {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa using Function.ne_iff.mp hy
  unfold aux_sym_1914
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuous_of_complex_lem_44 {N : ℕ} {A : Set ℂ} {y V : ℂ → AuxStruct22 N} (hy : ContinuousOn y A)
    (hV : ContinuousOn V A) (h0 : ∀ z ∈ A, y z ≠ 0) :
    ContinuousOn (fun z => aux_decl_566 (y z) (V z)) A := by
  have hn : ∀ {W : ℂ → AuxStruct22 N}, ContinuousOn W A → ContinuousOn (fun z => aux_sym_1914 (W z)) A := by
    intro W hW
    unfold aux_sym_1914
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hW).norm.pow 2
  have hd : ContinuousOn (fun z => star (y z) ⬝ᵥ V z) A := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn hy).star).mul ((continuous_apply i).comp_continuousOn hV)
  unfold aux_decl_566
  refine ContinuousOn.div (((hn hy).mul (hn hV)).sub (hd.norm.pow 2)) ((hn hy).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (aux_lt_lem_788 (h0 z hz)).ne'

theorem complex_deriv_le_lem_6 {N : ℕ} {S : Set (AuxStruct22 N)} (hS : 0 ∉ S) {X : ℂ → AuxStruct22 N}
    (hX : DifferentiableOn ℂ X (ball 0 1)) (h_step_20085 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {M : ℝ} (hM : 0 < M)
    (h_step_34892 : 64 * M ^ 2 ≤ aux_decl_566 (X 0) (deriv X 0)) :
    ∃ g : ℂ → AuxStruct22 N, DifferentiableOn ℂ g (ball 0 M) ∧ (∀ z ∈ ball (0 : ℂ) M, g z ∈ S) ∧
      aux_decl_566 (g 0) (deriv g 0) = 1 ∧ ∀ z ∈ ball (0 : ℂ) M, aux_decl_566 (g z) (deriv g z) ≤ 16 := by
  classical
  obtain ⟨Y, h_step_47949⟩ : ∃ Y : ℂ → AuxStruct22 N, Y = fun z => X (z / 2) := ⟨_, rfl⟩
  have h_step_6520 : ∀ z ∈ ball (0 : ℂ) 2, z / 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_div] at hz ⊢
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have h_step_2905 : ∀ z ∈ ball (0 : ℂ) 2, Y z ∈ S := fun z hz => by rw [h_step_47949]; exact h_step_20085 _ (h_step_6520 z hz)
  have h_step_33655 : ∀ z ∈ ball (0 : ℂ) 2, Y z ≠ 0 := fun z hz h => hS (h ▸ h_step_2905 z hz)
  have h_step_53363 : ∀ z ∈ ball (0 : ℂ) 2, HasDerivAt Y ((1 / 2 : ℂ) • deriv X (z / 2)) z := by
    intro z hz
    have h1 : HasDerivAt X (deriv X (z / 2)) (z / 2) :=
      (hX.differentiableAt (isOpen_ball.mem_nhds (h_step_6520 z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℂ)
    rw [h_step_47949]
    exact h1.scomp z h2
  have h_step_22138 : DifferentiableOn ℂ Y (ball 0 2) := fun z hz =>
    (h_step_53363 z hz).differentiableAt.differentiableWithinAt
  have h_step_43200 : DifferentiableOn ℂ (deriv Y) (ball 0 2) := h_step_22138.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  set k : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) ^ 2 * aux_decl_566 (Y z) (deriv Y z) with h_step_4589
  have hk : ContinuousOn k (closedBall 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuous_of_complex_lem_44 (h_step_22138.continuousOn.mono hsub) (h_step_43200.continuousOn.mono hsub)
      fun z hz => h_step_33655 z (hsub hz)
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hk
  have aux_sym_6142 : k 0 = (1 / 4) * aux_decl_566 (X 0) (deriv X 0) := by
    have h := (h_step_53363 0 (mem_ball_self (by norm_num))).deriv
    have h_step_33296 : Y 0 = X 0 := by rw [h_step_47949]; simp
    simp only [h_step_4589]
    rw [h, norm_eq_of_complex_lem_17, h_step_33296, zero_div]
    norm_num
  set aux_sym_9930 := k z₀ with h_step_388
  have h_step_43866 : 16 * M ^ 2 ≤ aux_sym_9930 := by
    have : k 0 ≤ k z₀ := hmax (mem_closedBall_self zero_le_one)
    rw [aux_sym_6142] at this
    nlinarith
  have h_step_54330 : 0 < aux_sym_9930 := by nlinarith
  have h_step_35888 : ‖z₀‖ ≤ 1 := by simpa using hz₀
  have h_step_42109 : ‖z₀‖ < 1 := by
    rcases h_step_35888.lt_or_eq with h | h
    · exact h
    · exfalso
      have : aux_sym_9930 = 0 := by simp [h_step_388, h_step_4589, h]
      linarith
  set a : ℝ := 1 - ‖z₀‖ ^ 2 with ha
  have h_step_39571 : 0 < a := by nlinarith [norm_nonneg z₀]
  have aux_sym_2090 : a ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  set F₀ := aux_decl_566 (Y z₀) (deriv Y z₀) with hF₀
  have h_step_5925 : aux_sym_9930 = a ^ 2 * F₀ := rfl
  set μ := Real.sqrt aux_sym_9930 with hμ
  have h_step_40290 : 0 < μ := Real.sqrt_pos.2 h_step_54330
  have h_step_34773 : μ ^ 2 = aux_sym_9930 := Real.sq_sqrt h_step_54330.le
  have h_step_2533 : 4 * M ≤ μ := Real.le_sqrt_of_sq_le (by nlinarith)
  set ρ : ℝ := a / μ with hρ
  have h_step_4685 : 0 < ρ := div_pos h_step_39571 h_step_40290
  have h_step_37177 : ρ ^ 2 * aux_sym_9930 = a ^ 2 := by
    rw [hρ, div_pow, h_step_34773]; field_simp
  obtain ⟨g, h_step_45057⟩ : ∃ g : ℂ → AuxStruct22 N, g = fun w => Y (z₀ + (ρ : ℂ) * w) := ⟨_, rfl⟩
  have aux_sym_2202 : ∀ w ∈ ball (0 : ℂ) M, ‖z₀ + (ρ : ℂ) * w‖ < 1 ∧ a / 4 ≤ 1 - ‖z₀ + (ρ : ℂ) * w‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M := by simpa using hw
    have h_step_779 : ‖(ρ : ℂ) * w‖ < a / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h_step_4685.le]
      have : ρ * ‖w‖ < ρ * (μ / 4) := mul_lt_mul_of_pos_left (by linarith) h_step_4685
      calc ρ * ‖w‖ < ρ * (μ / 4) := this
        _ = a / 4 := by rw [hρ]; field_simp
    have h_step_35581 := norm_add_le z₀ ((ρ : ℂ) * w)
    set t := ‖z₀ + (ρ : ℂ) * w‖
    have aux_sym_9449 : 0 ≤ t := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have hgmem : ∀ w ∈ ball (0 : ℂ) M, z₀ + (ρ : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    intro w hw
    have := (aux_sym_2202 w hw).1
    simp only [mem_ball, dist_zero_right]
    linarith
  have hgd : ∀ w ∈ ball (0 : ℂ) M, HasDerivAt g ((ρ : ℂ) • deriv Y (z₀ + (ρ : ℂ) * w)) w := by
    intro w hw
    have h1 : HasDerivAt Y (deriv Y (z₀ + (ρ : ℂ) * w)) (z₀ + (ρ : ℂ) * w) :=
      (h_step_22138.differentiableAt (isOpen_ball.mem_nhds (hgmem w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => z₀ + (ρ : ℂ) * w) (ρ : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (ρ : ℂ)).const_add z₀
    rw [h_step_45057]
    exact h1.scomp w h2
  have h_step_38784 : ∀ w ∈ ball (0 : ℂ) M,
      aux_decl_566 (g w) (deriv g w) = ρ ^ 2 * aux_decl_566 (Y (z₀ + (ρ : ℂ) * w)) (deriv Y (z₀ + (ρ : ℂ) * w)) := by
    intro w hw
    rw [(hgd w hw).deriv, norm_eq_of_complex_lem_17, Complex.norm_real, Real.norm_of_nonneg h_step_4685.le, h_step_45057]
  have h_step_15812 : (0 : ℂ) ∈ ball (0 : ℂ) M := mem_ball_self hM
  refine ⟨g, fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => by rw [h_step_45057]; exact h_step_2905 _ (hgmem w hw), ?_, ?_⟩
  · rw [h_step_38784 0 h_step_15812]
    simp only [mul_zero, add_zero]
    rw [← hF₀]
    have h3 : ρ ^ 2 * F₀ * aux_sym_9930 = 1 * aux_sym_9930 := by
      calc ρ ^ 2 * F₀ * aux_sym_9930 = (ρ ^ 2 * aux_sym_9930) * F₀ := by ring
        _ = a ^ 2 * F₀ := by rw [h_step_37177]
        _ = 1 * aux_sym_9930 := by rw [h_step_5925, one_mul]
    exact mul_right_cancel₀ h_step_54330.ne' h3
  · intro w hw
    rw [h_step_38784 w hw]
    obtain ⟨aux_sym_10234, hza⟩ := aux_sym_2202 w hw
    set z := z₀ + (ρ : ℂ) * w
    set F := aux_decl_566 (Y z) (deriv Y z)
    have h_step_49685 : (1 - ‖z‖ ^ 2) ^ 2 * F ≤ aux_sym_9930 := hmax (by simpa using aux_sym_10234.le)
    have hb : a ^ 2 / 16 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      have h4 : 0 ≤ a / 4 := by positivity
      have := pow_le_pow_left₀ h4 hza 2
      linarith [show (a / 4) ^ 2 = a ^ 2 / 16 by ring]
    rcases le_or_gt F 0 with hF | hF
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hF]
    · have h1 : a ^ 2 * F ≤ 16 * aux_sym_9930 := by
        have := mul_le_mul_of_nonneg_right hb hF.le
        linarith
      have h2 : ρ ^ 2 * F * aux_sym_9930 ≤ 16 * aux_sym_9930 := by
        calc ρ ^ 2 * F * aux_sym_9930 = (ρ ^ 2 * aux_sym_9930) * F := by ring
          _ = a ^ 2 * F := by rw [h_step_37177]
          _ ≤ 16 * aux_sym_9930 := h1
      exact le_of_mul_le_mul_right (by linarith) h_step_54330

end aux_sym_5167.AuxNs5459.MeasureMatrixNs52
