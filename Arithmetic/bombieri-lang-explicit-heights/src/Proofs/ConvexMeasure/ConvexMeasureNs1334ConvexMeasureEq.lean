import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1334

variable {n : ℕ}

private lemma convex_measure_eq_zero_of_supp_lem_6 {β : Type} [Zero β] [TopologicalSpace β] {f : Space2 n → β} {x : Space2 n}
    (hx : x ∉ tsupport f) : f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

private lemma cont_eq_of_supp_lem {U : Set (Space2 n)} {ψ φ : Space2 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Continuous (fun x => ψ x * φ x) :=
  ContinuousOn.continuous_of_tsupport_subset (hψ.continuousOn.mul hφ) hU
    ((tsupport_mul_subset_left).trans hs)

private lemma convex_measure_prop_of_supp_lem_4 {f g : Space2 n → ℝ} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ tsupport g) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hg (isClosed_tsupport f) (closure_minimal h (isClosed_tsupport g))

private lemma integrable_eq_of_cont_supp_lem {U : Set (Space2 n)} {ψ φ : Space2 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (h_step_hyp_23174 : HasCompactSupport ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * φ x) :=
  (cont_eq_of_supp_lem hU hψ hφ hs).integrable_of_hasCompactSupport h_step_hyp_23174.mul_right

private lemma deriv_integral_eq_of_supp_lem {χ v : Space2 n → ℝ} {U : Set (Space2 n)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 2 χ) (h_step_hyp_18932 : HasCompactSupport χ) (hsU : tsupport χ ⊆ U)
    (core_arithmetic_eq_lem_15176 : ContDiffOn ℝ 2 v U) (u : Space2 n) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, fderiv ℝ (fderiv ℝ χ) x u u * v x := by
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := core_arithmetic_eq_lem_15176.fderiv_of_isOpen hU (by norm_num)
  have matrix_linear_eq_lem_4296 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
  have h_step_hyp_42908 : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (core_arithmetic_eq_lem_15176.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have h_mem_hyp_3386 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x := fun x hx =>
    ((hv1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set g₁ : Space2 n → ℝ := fun x => fderiv ℝ v x u with hg₁
  have h_mem_hyp_3480 : ∀ x ∈ U, HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ v) x)) x := fun x hx =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (h_mem_hyp_3386 x hx)
  have h_deriv_mem_hyp_2 : ∀ x ∈ U, fderiv ℝ g₁ x u = fderiv ℝ (fderiv ℝ v) x u u := fun x hx => by
    rw [(h_mem_hyp_3480 x hx).fderiv]; rfl
  have h_cont_hyp_90 : ContinuousOn g₁ U :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hv1.continuousOn)
  have h_cont_hyp_220 : ContinuousOn (fun x => fderiv ℝ g₁ x u) U := by
    have : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ v) x u u) U :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ (Space2 n →L[ℝ] ℝ) u).continuous).comp_continuousOn matrix_linear_eq_lem_4296
    exact this.congr fun x hx => h_deriv_mem_hyp_2 x hx
  have h_step_hyp_23344 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have h_step_hyp_23934 : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.differentiable (by norm_num)) x
  set f₂ : Space2 n → ℝ := fun x => fderiv ℝ χ x u with hf₂
  have h_step_hyp_13914 : ∀ x, HasFDerivAt f₂
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ χ) x)) x := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((h_step_hyp_23344.differentiable (by norm_num)) x).hasFDerivAt
  have hf₂' : ∀ x, fderiv ℝ f₂ x u = fderiv ℝ (fderiv ℝ χ) x u u := fun x => by
    rw [(h_step_hyp_13914 x).fderiv]; rfl
  have h_cont_hyp_98 : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp h_step_hyp_23344.continuous
  have h_cont_hyp_92 : Continuous (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space2 n →L[ℝ] ℝ) u).continuous).comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have h_supp_subset_hyp_44 : Function.support f₂ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ χ x = 0 := convex_measure_eq_zero_of_supp_lem_6 (fun h' => h (tsupport_fderiv_subset ℝ h'))
    simp [hf₂, this]
  have h_supp_subset_hyp_22 : tsupport f₂ ⊆ tsupport χ := closure_minimal h_supp_subset_hyp_44 (isClosed_tsupport χ)
  have h_step_hyp_49994 : HasCompactSupport f₂ := convex_measure_prop_of_supp_lem_4 h_step_hyp_18932 h_supp_subset_hyp_44
  have h_supp_hyp : Function.support (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := convex_measure_eq_zero_of_supp_lem_6
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    simp [this]
  have h_step_hyp_33534 : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    convex_measure_prop_of_supp_lem_4 h_step_hyp_18932 h_supp_hyp
  have h_supp_hyp_6 : tsupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ :=
    closure_minimal h_supp_hyp (isClosed_tsupport χ)
  have hvc : ContinuousOn v U := core_arithmetic_eq_lem_15176.continuousOn
  have h_cont_hyp_176 : ContinuousOn (fun x => fderiv ℝ v x u) U := h_cont_hyp_90
  have core_arithmetic_prop_lem_2390 : ∫ x, χ x * fderiv ℝ g₁ x u = -∫ x, fderiv ℝ χ x u * g₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_eq_of_cont_supp_lem hU h_cont_hyp_98 h_step_hyp_49994 h_cont_hyp_90 (h_supp_subset_hyp_22.trans hsU))
      (integrable_eq_of_cont_supp_lem hU hχ.continuous h_step_hyp_18932 h_cont_hyp_220 hsU)
      (integrable_eq_of_cont_supp_lem hU hχ.continuous h_step_hyp_18932 h_cont_hyp_90 hsU)
      (fun x _ => h_step_hyp_23934 x)
      (fun x hx => (h_mem_hyp_3480 x (hsU hx)).differentiableAt)
  have core_arithmetic_prop_lem_2588 : ∫ x, f₂ x * fderiv ℝ v x u = -∫ x, fderiv ℝ f₂ x u * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have := integrable_eq_of_cont_supp_lem hU h_cont_hyp_92 h_step_hyp_33534 hvc (h_supp_hyp_6.trans hsU)
        exact this.congr (Eventually.of_forall fun x => by simp only [hf₂' x]))
      (integrable_eq_of_cont_supp_lem hU h_cont_hyp_98 h_step_hyp_49994 h_cont_hyp_176 (h_supp_subset_hyp_22.trans hsU))
      (integrable_eq_of_cont_supp_lem hU h_cont_hyp_98 h_step_hyp_49994 hvc (h_supp_subset_hyp_22.trans hsU))
      (fun x _ => (h_step_hyp_13914 x).differentiableAt)
      (fun x hx => h_step_hyp_42908 x (hsU (h_supp_subset_hyp_22 hx)))
  have lhs : ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, χ x * fderiv ℝ g₁ x u := by
    congr 1; funext x
    by_cases hx : x ∈ U
    · rw [h_deriv_mem_hyp_2 x hx]
    · have : χ x = 0 := convex_measure_eq_zero_of_supp_lem_6 (fun h => hx (hsU h))
      simp [this]
  rw [lhs, core_arithmetic_prop_lem_2390]
  change -∫ x, f₂ x * fderiv ℝ v x u = _
  rw [core_arithmetic_prop_lem_2588, neg_neg]
  congr 1; funext x; rw [hf₂' x]

theorem abs_integral_ne_lem {n : ℕ} (y₀ : Space2 n) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (b : ℝ) (v : Space2 n → ℝ), (∀ y ∈ ball y₀ r₂, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball y₀ r₂, |v y| ≤ b) → (∀ y ∈ ball y₀ r₂, 0 ≤ sumDef_464 v y) →
        ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (sumDef_464 v y) ≤ ENNReal.ofReal b * C := by
  let χ : ContDiffBump y₀ := ⟨r₁, (r₁ + r₂) / 2, h₁, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have h_step_hyp_18932 : HasCompactSupport χ := χ.hasCompactSupport
  set U : Set (Space2 n) := ball y₀ r₂ with h_step_hyp_7584
  have hU : IsOpen U := isOpen_ball
  have hsU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  set Q : (Space2 n → ℝ) → Space2 n → Space2 n → ℝ := fun f x u => fderiv ℝ (fderiv ℝ f) x u u with hQ
  have matrix_linear_mem_lem_1702 : ∀ (f : Space2 n → ℝ) x, sumDef_464 f x = ∑ j, (Q f x (convexMeasureDef_898 j) + Q f x (I • convexMeasureDef_898 j)) / 4 := by
    intro f x; rfl
  set T : Space2 n → ℝ := sumDef_464 χ with hT
  have h_step_hyp_52644 : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have h_cont_hyp_26 : ∀ u, Continuous (fun x => Q χ x u) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space2 n →L[ℝ] ℝ) u).continuous).comp h_step_hyp_52644
  have h_mem_hyp_1064 : Continuous T := by
    have : T = fun x => ∑ j, (Q χ x (convexMeasureDef_898 j) + Q χ x (I • convexMeasureDef_898 j)) / 4 := funext fun x => matrix_linear_mem_lem_1702 χ x
    rw [this]
    exact continuous_finsetSum _ fun j _ => ((h_cont_hyp_26 _).add (h_cont_hyp_26 _)).div_const _
  have val_fld_2864 : ∀ x, x ∉ tsupport χ → T x = 0 := by
    intro x hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := convex_measure_eq_zero_of_supp_lem_6
      (fun h' => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    rw [hT, matrix_linear_mem_lem_1702]; simp [hQ, this]
  have hTs : Function.support T ⊆ tsupport χ := fun x hx => by
    by_contra h; exact hx (val_fld_2864 x h)
  have h_step_hyp_2552 : HasCompactSupport T := convex_measure_prop_of_supp_lem_4 h_step_hyp_18932 hTs
  have h_supp_subset_hyp_8 : tsupport T ⊆ U := (closure_minimal hTs (isClosed_tsupport χ)).trans hsU
  refine ⟨ENNReal.ofReal (∫ x, |T x|), ENNReal.ofReal_ne_top, ?_⟩
  intro b v core_arithmetic_eq_lem_15176 hb hnn
  have polynomial_rings_eq_lem_496 : 0 ≤ b := (abs_nonneg _).trans (hb y₀ (mem_ball_self (h₁.trans h₁₂)))
  have hvU : ContDiffOn ℝ 2 v U := fun x hx => (core_arithmetic_eq_lem_15176 x hx).contDiffWithinAt
  have hvc : ContinuousOn v U := hvU.continuousOn
  have h_eq_hyp_7032 : ∀ u, ContinuousOn (fun x => Q v x u) U := fun u => by
    have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by norm_num)
    have matrix_linear_eq_lem_4296 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
      (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Space2 n →L[ℝ] ℝ) u).continuous).comp_continuousOn matrix_linear_eq_lem_4296
  have h_integrable_hyp_90 : ∀ u, Integrable (fun x => χ x * Q v x u) := fun u =>
    integrable_eq_of_cont_supp_lem hU hχ.continuous h_step_hyp_18932 (h_eq_hyp_7032 u) hsU
  have h_integrable_hyp_38 : ∀ u, Integrable (fun x => Q χ x u * v x) := fun u => by
    have artin_galois_eq_lem_9628 : Function.support (fun x => Q χ x u) ⊆ tsupport χ := by
      intro x hx
      by_contra h
      apply hx
      have : fderiv ℝ (fderiv ℝ χ) x = 0 := convex_measure_eq_zero_of_supp_lem_6
        (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
      simp [hQ, this]
    exact integrable_eq_of_cont_supp_lem hU (h_cont_hyp_26 u) (convex_measure_prop_of_supp_lem_4 h_step_hyp_18932 artin_galois_eq_lem_9628) hvc
      ((closure_minimal artin_galois_eq_lem_9628 (isClosed_tsupport χ)).trans hsU)
  have h_integral_hyp_12 : ∀ u, ∫ x, χ x * Q v x u = ∫ x, Q χ x u * v x := fun u =>
    deriv_integral_eq_of_supp_lem hU hχ h_step_hyp_18932 hsU hvU u
  have h_eq_hyp_2026 : (fun x => χ x * sumDef_464 v x) =
      fun x => ∑ j, (χ x * Q v x (convexMeasureDef_898 j) + χ x * Q v x (I • convexMeasureDef_898 j)) / 4 := by
    funext x; rw [matrix_linear_mem_lem_1702, Finset.mul_sum]; congr 1; funext j; ring
  have h_eq_hyp_600 : (fun x => T x * v x) =
      fun x => ∑ j, (Q χ x (convexMeasureDef_898 j) * v x + Q χ x (I • convexMeasureDef_898 j) * v x) / 4 := by
    funext x; rw [hT, matrix_linear_mem_lem_1702, Finset.sum_mul]; congr 1; funext j; ring
  have hint : Integrable (fun x => χ x * sumDef_464 v x) := by
    rw [h_eq_hyp_2026]
    exact integrable_finsetSum _ fun j _ => ((h_integrable_hyp_90 _).add (h_integrable_hyp_90 _)).div_const _
  have h_integrable_hyp_72 : Integrable (fun x => T x * v x) := by
    rw [h_eq_hyp_600]
    exact integrable_finsetSum _ fun j _ => ((h_integrable_hyp_38 _).add (h_integrable_hyp_38 _)).div_const _
  have heq : ∫ x, χ x * sumDef_464 v x = ∫ x, T x * v x := by
    have core_arithmetic_le_lem_4728 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (χ x * Q v x (convexMeasureDef_898 j) + χ x * Q v x (I • convexMeasureDef_898 j)) / 4) :=
      fun j _ => ((h_integrable_hyp_90 _).add (h_integrable_hyp_90 _)).div_const _
    have core_arithmetic_le_lem_2850 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (Q χ x (convexMeasureDef_898 j) * v x + Q χ x (I • convexMeasureDef_898 j) * v x) / 4) :=
      fun j _ => ((h_integrable_hyp_38 _).add (h_integrable_hyp_38 _)).div_const _
    rw [h_eq_hyp_2026, h_eq_hyp_600, integral_finsetSum _ core_arithmetic_le_lem_4728, integral_finsetSum _ core_arithmetic_le_lem_2850]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_div, integral_add (h_integrable_hyp_90 _) (h_integrable_hyp_90 _),
      integral_add (h_integrable_hyp_38 _) (h_integrable_hyp_38 _), h_integral_hyp_12, h_integral_hyp_12]
  have hnn' : ∀ x, 0 ≤ χ x * sumDef_464 v x := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (χ.nonneg' x) (hnn x hx)
    · have : χ x = 0 := convex_measure_eq_zero_of_supp_lem_6 (fun h => hx (hsU h))
      simp [this]
  have hbound : ∫ x, T x * v x ≤ ∫ x, |T x| * b := by
    refine integral_mono h_integrable_hyp_72 ((h_mem_hyp_1064.abs.integrable_of_hasCompactSupport h_step_hyp_2552.abs).mul_const b) ?_
    intro x
    by_cases hx : x ∈ U
    · calc T x * v x ≤ |T x * v x| := le_abs_self _
        _ = |T x| * |v x| := abs_mul _ _
        _ ≤ |T x| * b := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
    · have : T x = 0 := val_fld_2864 x (fun h => hx (hsU h))
      simp [this]
  calc ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (sumDef_464 v y)
      = ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (χ y * sumDef_464 v y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y * sumDef_464 v y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, χ y * sumDef_464 v y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn')).symm
    _ ≤ ENNReal.ofReal (∫ x, |T x| * b) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal b * ENNReal.ofReal (∫ x, |T x|) := by
        rw [integral_mul_const, mul_comm, ENNReal.ofReal_mul polynomial_rings_eq_lem_496]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1334
