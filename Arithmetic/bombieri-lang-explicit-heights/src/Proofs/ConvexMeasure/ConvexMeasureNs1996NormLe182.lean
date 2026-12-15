import Proofs.MatrixLinear.HyperbolicClassesDerivSumEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1996

variable {N : ℕ}

private lemma norm_le_lem_182 (c : ℂ) (u : Space2 N) : matrixNormSumDef (c • u) = ‖c‖ ^ 2 * matrixNormSumDef u := by
  simp [matrixNormSumDef, Finset.mul_sum, mul_pow]

private lemma cont_eq_lem_56 : Continuous (fun u : Space2 N => matrixNormSumDef u) := by
  unfold matrixNormSumDef
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma norm_sum_le_lem_18 (u : Space2 N) : matrixNormSumDef u ≤ N * ‖u‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma sqrt_norm_le_lem_6 (u : Space2 N) : ‖u‖ ^ 2 ≤ matrixNormSumDef u := by
  have h0 : 0 ≤ matrixNormSumDef u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : ‖u‖ ≤ Real.sqrt (matrixNormSumDef u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = matrixNormSumDef u := Real.sq_sqrt h0

theorem deriv_eq_of_diff_lem_94 {y x v w r : ℂ → Space2 N} {a : ℂ → ℂ} {t z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hy : ∀ u ∈ closedBall (0 : ℂ) 1, y u = x u + t • v u + t ^ 2 • w u + t ^ 3 • r u)
    (hx : DifferentiableAt ℂ x z) (core_arithmetic_eq_lem_15176 : DifferentiableAt ℂ v z) (hw : DifferentiableAt ℂ w z)
    (hr : DifferentiableAt ℂ r z) (ha : DifferentiableAt ℂ a z) :
    matrixNormSumDef (deriv (fun u => exp (-t * a u) • y u) z) / matrixNormSumDef (exp (-t * a z) • y z) =
      matrixNormSumDef (deriv x z + t • deriv v z + t ^ 2 • deriv w z + t ^ 3 • deriv r z -
        (t * deriv a z) • (x z + t • v z + t ^ 2 • w z + t ^ 3 • r z)) /
        matrixNormSumDef (x z + t • v z + t ^ 2 • w z + t ^ 3 • r z) := by
  have hyz : y =ᶠ[𝓝 z] fun u => x u + t • v u + t ^ 2 • w u + t ^ 3 • r u := by
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu using hy u (ball_subset_closedBall hu)
  have hdy : HasDerivAt y (deriv x z + t • deriv v z + t ^ 2 • deriv w z + t ^ 3 • deriv r z) z :=
    (((hx.hasDerivAt.add (core_arithmetic_eq_lem_15176.hasDerivAt.const_smul t)).add (hw.hasDerivAt.const_smul (t ^ 2))).add
      (hr.hasDerivAt.const_smul (t ^ 3))).congr_of_eventuallyEq hyz
  have h_step_hyp_28484 : y z = x z + t • v z + t ^ 2 • w z + t ^ 3 • r z := hy z (ball_subset_closedBall hz)
  have he : HasDerivAt (fun u => exp (-t * a u)) (exp (-t * a z) * (-t * deriv a z)) z :=
    (ha.hasDerivAt.const_mul (-t)).cexp
  have hd := he.smul hdy
  rw [show (fun u => exp (-t * a u) • y u) = (fun u => exp (-t * a u)) • y from rfl, hd.deriv, h_step_hyp_28484]
  set D := deriv x z + t • deriv v z + t ^ 2 • deriv w z + t ^ 3 • deriv r z
  set P := x z + t • v z + t ^ 2 • w z + t ^ 3 • r z
  have abelianHeightsDef_556 : exp (-t * a z) • D + (exp (-t * a z) * (-t * deriv a z)) • P =
      exp (-t * a z) • (D - (t * deriv a z) • P) := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  rw [abelianHeightsDef_556, norm_le_lem_182, norm_le_lem_182]
  have coeff_ne_zero_of_val_lem : ‖exp (-t * a z)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (exp_ne_zero _))
  rw [mul_div_mul_left _ _ coeff_ne_zero_of_val_lem]

theorem integrable_deriv_eq_of_analytic_lem_10 {f : ℂ → Space2 N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => matrixNormSumDef (deriv f z)) (ball 0 1) := by
  have hc : ContinuousOn (fun z => matrixNormSumDef (deriv f z)) (closedBall 0 1) :=
    cont_eq_lem_56.comp_continuousOn hf.deriv.continuousOn
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

theorem integrable_deriv_eq_of_analytic_lem_2 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_deriv_eq_of_analytic_lem_8 {f : ℂ → Space2 N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

theorem deriv_integral_le_lem {T : ℝ} {f : ℂ → Space2 N} (hf : IsAnalyticDerivNormLePred T f) :
    ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv f z) ≤ N * T := by
  obtain ⟨han, -, hT⟩ := hf
  calc ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono (integrable_deriv_eq_of_analytic_lem_10 han) ((integrable_deriv_eq_of_analytic_lem_8 han).const_mul _)
          fun z => norm_sum_le_lem_18 _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg N)

theorem abs_le_of_norm_lem_14 {T : ℝ} {l x : Space2 N} (h : l ⬝ᵥ x = 1) (hl : ‖l‖ ≤ T) :
    (1 / ((N : ℝ) * |T| + 1)) ^ 2 ≤ matrixNormSumDef x := by
  have h1 : (1 : ℝ) ≤ N * |T| * ‖x‖ := by
    have : ‖l ⬝ᵥ x‖ ≤ ∑ i, ‖l i‖ * ‖x i‖ := by
      unfold dotProduct
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    rw [h, norm_one] at this
    refine this.trans ?_
    calc ∑ i, ‖l i‖ * ‖x i‖ ≤ ∑ _i : Fin N, |T| * ‖x‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul ((norm_le_pi_norm l i).trans (hl.trans (le_abs_self T)))
            (norm_le_pi_norm x i) (norm_nonneg _) (abs_nonneg T)
      _ = N * |T| * ‖x‖ := by simp [mul_assoc]
  have hpos : (0 : ℝ) < N * |T| + 1 := by positivity
  have hx : 1 / ((N : ℝ) * |T| + 1) ≤ ‖x‖ := by
    rw [div_le_iff₀ hpos]
    nlinarith [norm_nonneg x]
  exact (pow_le_pow_left₀ (by positivity) hx 2).trans (sqrt_norm_le_lem_6 x)

end Arithmetic2.Hyperbolic.ConvexMeasureNs1996
