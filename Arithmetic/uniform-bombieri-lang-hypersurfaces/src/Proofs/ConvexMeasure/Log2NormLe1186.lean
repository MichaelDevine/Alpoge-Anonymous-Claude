import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs1454NormLe1026

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private lemma norm_le_lem_1186 (v : Space2 N) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  have h0 : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have core_arithmetic_eq_lem_15176 : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) core_arithmetic_eq_lem_15176 2
    _ = matrixNormSumDef v := Real.sq_sqrt h0

private lemma norm_sum_le_lem_158 (v : Space2 N) : matrixNormSumDef v ≤ N * ‖v‖ ^ 2 := by
  calc matrixNormSumDef v ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma polynomial_rings_le_lem_1180 (v : Space2 N) : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_le_lem_182 (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma polynomial_rings_eq_lem_1604 (y V : Space2 N) (c : ℂ) : matrixNormDef y (c • V) = ‖c‖ ^ 2 * matrixNormDef y V := by
  simp only [matrixNormDef, norm_le_lem_182, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma deriv_integral_le_lem_2 (hD : IsDerivLogAbsExistsPred) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} {x : Space2 N} {ε : ℝ} {X : ℂ → Space2 N} (hφ : IsMatrixLinearNeZeroPred2 φ) (hε : 0 < ε)
    (hX : C.IsMvpolyPolyLePred δ φ ε x X) :
    ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      derivIntegralDef X - ∫ z in ball (0 : ℂ) r, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) ≤ K * (1 - r) := by
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  set f := matrixNormDef (X 0) (deriv X 0) with hf
  refine ⟨2 * (|f| + |b * derivIntegralDef X|) / ε, by positivity, fun r hr1 norm_le_lem_480 => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hadm, abs_exists_lem_488, hch⟩ := hb x X hX.1 r ⟨hr0, norm_le_lem_480⟩
  have hg := hX.2 _ hadm
  have h_step_hyp_19662 : DifferentiableAt ℂ X 0 :=
    hX.1.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have diff_deriv_eq_lem_12 : deriv (fun z => X (r * z)) 0 = (r : ℂ) • deriv X 0 := by
    have hh : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h_step_hyp_61424 : HasDerivAt X (deriv X 0) ((fun z : ℂ => (r : ℂ) * z) 0) := by
      simpa using h_step_hyp_19662.hasDerivAt
    exact (h_step_hyp_61424.scomp (0 : ℂ) hh).deriv
  simp only [MatrixLinearClassesNs.wittSubspaceDef_534, mul_zero, diff_deriv_eq_lem_12, polynomial_rings_eq_lem_1604, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    abs_exists_lem_488] at hg
  rw [← hf] at hg
  have h_log_le_hyp_998 : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le norm_le_lem_480.le)
  have diff_on_diff_exists_lem_8 : -Real.log r ≤ 2 * (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have h3 : 0 < r⁻¹ := inv_pos.2 hr0
    nlinarith
  have h1 : (1 - r ^ 2) * f ≤ (1 - r ^ 2) * |f| :=
    mul_le_mul_of_nonneg_left (le_abs_self f) (by nlinarith)
  have h2 : (1 - r ^ 2) * |f| ≤ 2 * (1 - r) * |f| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg f)
  have h3 : C.derivLogNormDef δ φ (fun z => X (r * z)) - C.derivLogNormDef δ φ X ≤ b * derivIntegralDef X * (-Real.log r) := by
    have := neg_abs_le (C.derivLogNormDef δ φ X - C.derivLogNormDef δ φ fun z => X (r * z))
    linarith
  have h4 : b * derivIntegralDef X * (-Real.log r) ≤ |b * derivIntegralDef X| * (2 * (1 - r)) :=
    mul_le_mul (le_abs_self _) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith

private lemma deriv_norm_exists_lem (hE : IsDiffOnDiffIntegrableExistsPred) (hD : IsDerivLogAbsExistsPred) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} {x : Space2 N} {ε : ℝ} {X : ℂ → Space2 N} (hφ : IsMatrixLinearNeZeroPred2 φ) (hε : 0 < ε)
    (hX : C.IsMvpolyPolyLePred δ φ ε x X) :
    ∃ M, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := deriv_integral_le_lem_2 hD hφ hε hX
  set e : ℂ → ℝ := fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) with he
  have h_step_hyp_46612 : derivIntegralDef X = ∫ z in ball (0 : ℂ) 1, e z := rfl
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  have coeff_ne_zero_of_val_lem : ∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1.1.2 z hz).1.1
  have hint : IntegrableOn e (ball 0 1) := hX.1.2.2
  have he0 : ∀ z, 0 ≤ e z := fun z => div_nonneg (polynomial_rings_le_lem_1180 _) (polynomial_rings_le_lem_1180 _)
  obtain ⟨b', hb'⟩ := hE N (derivIntegralDef X)
  have h_submodule_eq_hyp_12 : ∀ a : ℂ, 2 / 3 ≤ ‖a‖ → ‖a‖ < 1 → e a * (1 - ‖a‖) ≤ 6 * |b'| * K := by
    intro a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406
    set s := (1 - ‖a‖) / 2 with h_step_hyp_21154
    set r := (3 * ‖a‖ - 1) / 2 with h_step_hyp_7974
    have hs : 0 < s := by linarith
    have hsub : ball a s ⊆ ball 0 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le z a
      linarith
    have h_step_hyp_51202 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball a s) (ball (0 : ℂ) r) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hz'
      have h := norm_sub_norm_le a z
      rw [norm_sub_rev] at h
      linarith
    have hI : ∫ z in ball a s, e z ≤ derivIntegralDef X - ∫ z in ball (0 : ℂ) r, e z := by
      have hu := setIntegral_union hdisj measurableSet_ball (hint.mono_set hsub) (hint.mono_set h_step_hyp_51202)
      have hm : ∫ z in ball a s ∪ ball 0 r, e z ≤ ∫ z in ball (0 : ℂ) 1, e z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z)
          (union_subset hsub h_step_hyp_51202).eventuallyLE
      rw [h_step_hyp_46612]
      linarith
    have hIE : ∫ z in ball a s, e z ≤ derivIntegralDef X := by
      rw [h_step_hyp_46612]
      exact setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z) hsub.eventuallyLE
    have h_eq_hyp_3718 := hb' X a s hs (hd.mono hsub) (fun z hz => coeff_ne_zero_of_val_lem z (hsub hz)) (hint.mono_set hsub) hIE
    have hT := hK r (by linarith) (by linarith)
    have hI0 : 0 ≤ ∫ z in ball a s, e z := setIntegral_nonneg measurableSet_ball fun z _ => he0 z
    have h5 : b' * ∫ z in ball a s, e z ≤ |b'| * ∫ z in ball a s, e z :=
      mul_le_mul_of_nonneg_right (le_abs_self b') hI0
    have core_arithmetic_eq_lem_23628 : |b'| * ∫ z in ball a s, e z ≤ |b'| * (K * (1 - r)) :=
      mul_le_mul_of_nonneg_left (hI.trans hT) (abs_nonneg _)
    have h7 : s * (s * e a) ≤ s * (3 * |b'| * K) := by
      have h_dvd_hyp_98 : 1 - r = 3 * s := by linarith
      rw [h_dvd_hyp_98] at core_arithmetic_eq_lem_23628
      linarith
    have h_eq_hyp_32 := le_of_mul_le_mul_left h7 hs
    have h_step_hyp_48100 : e a * (1 - ‖a‖) = 2 * (s * e a) := by rw [h_step_hyp_21154]; ring
    linarith
  have h_step_hyp_22892 : IsCompact (closedBall (0 : ℂ) (2 / 3)) := isCompact_closedBall _ _
  have h_step_hyp_38568 : closedBall (0 : ℂ) (2 / 3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (deriv X) (ball 0 1) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨D, hD⟩ := h_step_hyp_22892.exists_bound_of_continuousOn (hdc.mono h_step_hyp_38568)
  obtain ⟨z0, h_step_hyp_21172, artin_galois_exists_of_submodule_matrix_lem⟩ := h_step_hyp_22892.exists_isMinOn (nonempty_closedBall.2 (by norm_num))
    (continuous_norm.comp_continuousOn (hd.continuousOn.mono h_step_hyp_38568))
  have hm : 0 < ‖X z0‖ := norm_pos_iff.2 (coeff_ne_zero_of_val_lem z0 (h_step_hyp_38568 h_step_hyp_21172))
  refine ⟨max (6 * |b'| * K * N) (D ^ 2 / ‖X z0‖ ^ 2), fun a ha => ?_⟩
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  by_cases polynomial_rings_lt_lem_106 : 2 / 3 ≤ ‖a‖
  · have h1 := h_submodule_eq_hyp_12 a polynomial_rings_lt_lem_106 ha'
    have hpos : 0 < matrixNormSumDef (X a) :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (coeff_ne_zero_of_val_lem a ha); positivity) (norm_le_lem_1186 _)
    have hq : matrixNormSumDef (deriv X a) = e a * matrixNormSumDef (X a) := (div_mul_cancel₀ _ hpos.ne').symm
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ matrixNormSumDef (deriv X a) * (1 - ‖a‖) :=
          mul_le_mul_of_nonneg_right (norm_le_lem_1186 _) (by linarith)
      _ = (e a * (1 - ‖a‖)) * matrixNormSumDef (X a) := by rw [hq]; ring
      _ ≤ (6 * |b'| * K) * (N * ‖X a‖ ^ 2) :=
          mul_le_mul h1 (norm_sum_le_lem_158 _) hpos.le (by positivity)
      _ = (6 * |b'| * K * N) * ‖X a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have matrix_linear_eq_lem_13314 : a ∈ closedBall (0 : ℂ) (2 / 3) := mem_closedBall_zero_iff.2 (by linarith)
    have h_eq_hyp_8248 := hD a matrix_linear_eq_lem_13314
    have matrix_linear_mem_lem_2736 : ‖X z0‖ ≤ ‖X a‖ := isMinOn_iff.1 artin_galois_exists_of_submodule_matrix_lem a matrix_linear_eq_lem_13314
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ D ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_eq_hyp_8248 2) (by linarith [norm_nonneg a]) (by linarith)
            (sq_nonneg _)
      _ = D ^ 2 / ‖X z0‖ ^ 2 * ‖X z0‖ ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ ≤ D ^ 2 / ‖X z0‖ ^ 2 * ‖X a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le matrix_linear_mem_lem_2736 2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem convex_measure_eq_lem_1088 : IsMatrixLinearEqPred570 := by
  intro _ hE hD N n C δ φ x ε X hφ hε hX
  obtain ⟨M, hM⟩ := deriv_norm_exists_lem hE hD hφ hε hX
  have hS : IsClosed {y : Space2 N | ∀ j, MvPolynomial.eval y (C.eqn j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  obtain ⟨Y, h_exists_hyp_348, hYX, h_mem_hyp_274, B, hB⟩ := Arithmetic2.Hyperbolic.CoreArithmeticNs1454.cont_norm_exists_of_diff_on_diff_lem hS hd
    (fun z hz => (hX.1.1.2 z hz).1.2) (hX.1.1.2 0 (mem_ball_self one_pos)).1.1 hM
  have h_tot_deg_le_hyp_96 : DifferentiableOn ℂ Y (ball 0 1) := hd.congr fun z hz => hYX hz
  refine ⟨Y, ⟨h_exists_hyp_348, h_tot_deg_le_hyp_96, ?_⟩, hYX, fun z hz => ⟨(h_mem_hyp_274 z hz).2, (h_mem_hyp_274 z hz).1⟩⟩
  have diff_deriv_eq_lem_12 : EqOn (deriv Y) (deriv X) (ball 0 1) := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hYX).deriv_eq
  refine (hX.1.2.2.const_mul ((N : ℝ) * B ^ 2)).mono'
    (((h_tot_deg_le_hyp_96.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  have h_eq_hyp_8498 : X z ≠ 0 := (hX.1.1.2 z hz).1.1
  have hpos : 0 < matrixNormSumDef (X z) := lt_of_lt_of_le (by positivity) (norm_le_lem_1186 (X z))
  have hXB : ‖X z‖ ≤ B := hYX hz ▸ hB z (ball_subset_closedBall hz)
  rw [diff_deriv_eq_lem_12 hz, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv X z‖ ^ 2 ≤ matrixNormSumDef (deriv X z) := norm_le_lem_1186 _
    _ = matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) * matrixNormSumDef (X z) := by field_simp
    _ ≤ matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) * (N * B ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le_lem_158 _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hXB 2) (Nat.cast_nonneg _)))
          (div_nonneg (polynomial_rings_le_lem_1180 _) hpos.le)
    _ = N * B ^ 2 * (matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) := mul_comm _ _

end Arithmetic2.Hyperbolic.Log2
