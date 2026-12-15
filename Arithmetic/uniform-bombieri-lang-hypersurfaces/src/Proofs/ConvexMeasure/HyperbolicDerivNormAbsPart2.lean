import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

private lemma deriv_norm_abs_exists_lem_2 (ψ : Space2 n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (y₀ : Space2 n) (r : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ y ∈ ball y₀ r, ∀ z, ‖z - y‖ ≤ 1 →
      |ψ z - ψ y - fderiv ℝ ψ y (z - y)| ≤ K * ‖z - y‖ ^ 2 := by
  have core_arithmetic_eq_lem_3242 : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have norm_le_lem_26 : Continuous (fderiv ℝ (fderiv ℝ ψ)) := core_arithmetic_eq_lem_3242.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_closedBall y₀ (r + 1)).exists_bound_of_continuousOn norm_le_lem_26.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun y hy z hz => ?_⟩
  have hsub : closedBall y ‖z - y‖ ⊆ closedBall y₀ (r + 1) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle x y y₀, (dist_eq_norm z y).symm ▸ hx]
  have h_mem_hyp_1420 : y ∈ closedBall y ‖z - y‖ := mem_closedBall_self (norm_nonneg _)
  have h_step_hyp_35344 : z ∈ closedBall y ‖z - y‖ := by rw [mem_closedBall, dist_eq_norm]
  have h_diff_hyp_74 : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have h_diff_hyp_80 : Differentiable ℝ (fderiv ℝ ψ) := core_arithmetic_eq_lem_3242.differentiable (by simp)
  have hlip : ∀ x ∈ closedBall y ‖z - y‖, ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ max K 0 * ‖z - y‖ := by
    intro x hx
    have := (convex_closedBall y ‖z - y‖).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ ψ)
      (fun x _ => h_diff_hyp_80 x) (fun x hx => (hK x (hsub hx)).trans (le_max_left K 0)) h_mem_hyp_1420 hx
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    rw [← dist_eq_norm]
    exact hx
  have hφ : ∀ x ∈ closedBall y ‖z - y‖, HasFDerivWithinAt (fun x => ψ x - fderiv ℝ ψ y x)
      (fderiv ℝ ψ x - fderiv ℝ ψ y) (closedBall y ‖z - y‖) x := fun x _ =>
    ((h_diff_hyp_74 x).hasFDerivAt.sub (fderiv ℝ ψ y).hasFDerivAt).hasFDerivWithinAt
  have := (convex_closedBall y ‖z - y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hlip h_mem_hyp_1420 h_step_hyp_35344
  rw [Real.norm_eq_abs] at this
  calc |ψ z - ψ y - fderiv ℝ ψ y (z - y)| = |ψ z - fderiv ℝ ψ y z - (ψ y - fderiv ℝ ψ y y)| := by
        rw [map_sub]; ring_nf
    _ ≤ max K 0 * ‖z - y‖ * ‖z - y‖ := this
    _ = max K 0 * ‖z - y‖ ^ 2 := by ring

private lemma sum_eq_lem_1472 (L : Space2 n →L[ℝ] ℝ) :
    ∃ a : Fin n → ℂ, ∀ v : Space2 n, (∑ j, a j * v j).re = L v := by
  refine ⟨fun j => (L (convexMeasureDef_898 j) : ℂ) - I * (L (I • convexMeasureDef_898 j) : ℂ), fun v => ?_⟩
  have core_arithmetic_eq_lem_15176 : v = ∑ j, ((v j).re • convexMeasureDef_898 j + (v j).im • (I • convexMeasureDef_898 j)) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext i
    by_cases hij : i = j
    · subst hij
      simp [convexMeasureDef_898]
    · simp [convexMeasureDef_898, hij]
  conv_rhs => rw [core_arithmetic_eq_lem_15176]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
  ring

private lemma exp_norm_eq_lem_18 (L : Space2 n →L[ℝ] ℝ) (c s : ℝ) (y : Space2 n) :
    ∃ h : Space2 n → ℂ, ContDiff ℂ ∞ h ∧ ∀ z, ‖h z‖ ^ 2 = Real.exp (s * (c + L (z - y))) := by
  obtain ⟨a, ha⟩ := sum_eq_lem_1472 L
  refine ⟨fun z => Complex.exp (((s / 2 : ℝ) : ℂ) * ((c : ℂ) + ∑ j, a j * (z j - y j))), ?_, fun z => ?_⟩
  · fun_prop
  · rw [Complex.norm_exp, ← Real.exp_nat_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have := ha (z - y)
    simp only [Pi.sub_apply] at this
    rw [this]
    congr 1
    push_cast
    ring

private lemma convex_measure_eq_of_diff_lem_34 (g h : Space2 n → ℂ) (z v : Space2 n)
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℂ h z) :
    derivDef_32 (fun x => g x * h x) z v = h z * derivDef_32 g z v := by
  have hh' := hh.hasFDerivAt.restrictScalars ℝ
  have hgh : HasFDerivAt (fun x => g x * h x)
      (g z • (fderiv ℂ h z).restrictScalars ℝ + h z • fderiv ℝ g z) z := hg.hasFDerivAt.mul hh'
  unfold derivDef_32
  rw [hgh.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  linear_combination (g z * fderiv ℂ h z v / 2) * I_mul_I

private lemma convex_measure_eq_zero_of_supp_lem_4 (g : Space2 n → ℂ) (z v : Space2 n) (hz : z ∉ tsupport g) :
    derivDef_32 g z v = 0 := by
  have h0 : fderiv ℝ g z = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
    exact fderiv_const_apply _
  simp [derivDef_32, h0]

theorem convex_measure_eq_lem_7512 : IsConvexMeasureEqPred188 := by
  intro n y₀ r w ψ hψ hpk C
  obtain ⟨K, hK0, hK⟩ := deriv_norm_abs_exists_lem_2 ψ hψ y₀ r
  obtain ⟨τ, hτ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hpk (C * Real.toNNReal (Real.exp (2 * K)))
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, eventually_ge_atTop ⌈τ⁻¹⌉₊] with m hm hm1
  obtain ⟨k, g, hk, hg, hdisj, h_sum_hyp_258⟩ := hm
  choose hgt y hyU hyr using hg
  choose h h_step_hyp_17194 h_le_hyp_6706 using fun i => exp_norm_eq_lem_18 (fderiv ℝ ψ (y i)) (ψ (y i)) (m * τ) (y i)
  have h_le_hyp_8702 : 0 < τ := hτ.1
  have h_step_hyp_49116 : 1 ≤ τ * m := by
    have h1 : τ⁻¹ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm1)
    have := mul_le_mul_of_nonneg_left h1 h_le_hyp_8702.le
    rwa [mul_inv_cancel₀ h_le_hyp_8702.ne'] at this
  have h_step_hyp_44462 : ∀ z, Real.exp (-((m : ℝ) • (w + τ • ψ)) z) =
      Real.exp (-((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) z) * Real.exp (-(m * τ * ψ z)) := by
    intro z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]
    rw [← Real.exp_add]
    ring_nf
  have hfac : ∀ i, ∀ z ∈ tsupport (g i), Real.exp (-K) ≤ ‖h i z‖ ^ 2 * Real.exp (-(m * τ * ψ z)) ∧
      ‖h i z‖ ^ 2 * Real.exp (-(m * τ * ψ z)) ≤ Real.exp K := by
    intro i z hz
    have hd := hyr i z hz
    have core_arithmetic_le_lem_1142 : 0 ≤ ‖z - y i‖ ^ 2 := sq_nonneg _
    have h_val_hyp_138 : ‖z - y i‖ ≤ 1 := by
      by_contra hc
      replace hc := not_le.mp hc
      have : 1 < ‖z - y i‖ ^ 2 := by nlinarith
      nlinarith
    have hR := hK (y i) (hyU i) z h_val_hyp_138
    rw [h_le_hyp_6706, ← Real.exp_add]
    have h_le_hyp_2224 : 0 ≤ (m : ℝ) * τ := by positivity
    have hb : |(m : ℝ) * τ * (ψ z - ψ (y i) - fderiv ℝ ψ (y i) (z - y i))| ≤ K := by
      rw [abs_mul, abs_of_nonneg h_le_hyp_2224]
      calc (m : ℝ) * τ * |ψ z - ψ (y i) - fderiv ℝ ψ (y i) (z - y i)|
          ≤ (m : ℝ) * τ * (K * ‖z - y i‖ ^ 2) := mul_le_mul_of_nonneg_left hR h_le_hyp_2224
        _ = K * (τ * m * ‖z - y i‖ ^ 2) := by ring
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hd hK0
        _ = K := mul_one K
    have he : (m : ℝ) * τ * (ψ (y i) + fderiv ℝ ψ (y i) (z - y i)) + -(m * τ * ψ z) =
        -((m : ℝ) * τ * (ψ z - ψ (y i) - fderiv ℝ ψ (y i) (z - y i))) := by ring
    rw [he]
    constructor
    · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1])
  refine ⟨k, fun i z => g i z * h i z, ?_, fun i => ⟨⟨(hgt i).1.mul ((h_step_hyp_17194 i).restrict_scalars ℝ),
    (hgt i).2.1.mul_right, (tsupport_mul_subset_left).trans (hgt i).2.2⟩, y i, hyU i,
    fun z hz => hyr i z (tsupport_mul_subset_left hz)⟩,
    fun i j hij => (hdisj hij).mono tsupport_mul_subset_left tsupport_mul_subset_left, fun i => ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.exp (2 * K) := Real.one_le_exp (by linarith)
    calc (C : ℝ) * τ * m ^ n ≤ ((C : ℝ) * Real.exp (2 * K)) * τ * m ^ n := by
          gcongr
          exact le_mul_of_one_le_right C.2 h1
      _ = ((C * Real.toNNReal (Real.exp (2 * K)) : NNReal) : ℝ) * τ * m ^ n := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
      _ ≤ k := hk
  have hA : mass_2 (ball y₀ r) (fun z => matrixNormSumDef fun j => derivDef_32 (fun x => g i x * h i x) z (convexMeasureDef_898 j))
        ((m : ℝ) • (w + τ • ψ)) ≤ ENNReal.ofReal (Real.exp K) *
        mass_2 (ball y₀ r) (fun z => matrixNormSumDef fun j => derivDef_32 (g i) z (convexMeasureDef_898 j)) ((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) := by
    unfold mass_2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hdb : ∀ j, derivDef_32 (fun x => g i x * h i x) z (convexMeasureDef_898 j) = h i z * derivDef_32 (g i) z (convexMeasureDef_898 j) := fun j =>
      convex_measure_eq_of_diff_lem_34 _ _ _ _ (((hgt i).1.differentiable (by simp)) z)
        (((h_step_hyp_17194 i).differentiable (by simp)) z)
    have hns : (matrixNormSumDef fun j => derivDef_32 (fun x => g i x * h i x) z (convexMeasureDef_898 j)) =
        ‖h i z‖ ^ 2 * matrixNormSumDef fun j => derivDef_32 (g i) z (convexMeasureDef_898 j) := by
      simp only [matrixNormSumDef, hdb, norm_mul, mul_pow, Finset.mul_sum]
    beta_reduce
    rw [hns, h_step_hyp_44462]
    have h0 : 0 ≤ (matrixNormSumDef fun j => derivDef_32 (g i) z (convexMeasureDef_898 j)) := Finset.sum_nonneg fun j _ => sq_nonneg _
    by_cases hz : z ∈ tsupport (g i)
    · have := mul_le_mul_of_nonneg_left (hfac i z hz).2
        (mul_nonneg h0 (Real.exp_pos (-((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) z)).le)
      calc _ = (matrixNormSumDef fun j => derivDef_32 (g i) z (convexMeasureDef_898 j)) * Real.exp (-((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) z) *
            (‖h i z‖ ^ 2 * Real.exp (-(m * τ * ψ z))) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have : (matrixNormSumDef fun j => derivDef_32 (g i) z (convexMeasureDef_898 j)) = 0 := by
        simp [matrixNormSumDef, convex_measure_eq_zero_of_supp_lem_4 _ _ _ hz]
      simp [this]
  have hB : ENNReal.ofReal (Real.exp (-K)) *
        mass_2 (ball y₀ r) (fun z => ‖g i z‖ ^ 2) ((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) ≤
      mass_2 (ball y₀ r) (fun z => ‖g i z * h i z‖ ^ 2) ((m : ℝ) • (w + τ • ψ)) := by
    unfold mass_2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    beta_reduce
    rw [h_step_hyp_44462, norm_mul, mul_pow]
    by_cases hz : z ∈ tsupport (g i)
    · have := mul_le_mul_of_nonneg_left (hfac i z hz).1
        (mul_nonneg (sq_nonneg ‖g i z‖) (Real.exp_pos (-((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) z)).le)
      calc _ = ‖g i z‖ ^ 2 * Real.exp (-((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) z) * Real.exp (-K) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have e : ENNReal.ofReal (Real.exp (2 * K)) * ENNReal.ofReal (Real.exp (-K)) = ENNReal.ofReal (Real.exp K) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have coeff_ne_zero_of_val_lem : ENNReal.ofReal (Real.exp (-K)) ≠ 0 := by simp [Real.exp_pos]
  calc (C : ENNReal) * mass_2 (ball y₀ r) (fun z => matrixNormSumDef fun j => derivDef_32 (fun x => g i x * h i x) z (convexMeasureDef_898 j))
        ((m : ℝ) • (w + τ • ψ))
      ≤ C * (ENNReal.ofReal (Real.exp K) *
        mass_2 (ball y₀ r) (fun z => matrixNormSumDef fun j => derivDef_32 (g i) z (convexMeasureDef_898 j)) ((m : ℝ) • (w + τ • (0 : Space2 n → ℝ)))) := by
        gcongr
    _ = ((C * Real.toNNReal (Real.exp (2 * K)) : NNReal) : ENNReal) *
        mass_2 (ball y₀ r) (fun z => matrixNormSumDef fun j => derivDef_32 (g i) z (convexMeasureDef_898 j)) ((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) *
        ENNReal.ofReal (Real.exp (-K)) := by
        rw [ENNReal.coe_mul, ← e]
        change _ = (C : ENNReal) * ENNReal.ofReal (Real.exp (2 * K)) * _ * _
        ring
    _ < ENNReal.ofReal (τ * m) * mass_2 (ball y₀ r) (fun z => ‖g i z‖ ^ 2) ((m : ℝ) • (w + τ • (0 : Space2 n → ℝ))) *
        ENNReal.ofReal (Real.exp (-K)) := by
        rw [mul_comm _ (ENNReal.ofReal (Real.exp (-K))), mul_comm _ (ENNReal.ofReal (Real.exp (-K)))]
        exact ENNReal.mul_lt_mul_right coeff_ne_zero_of_val_lem ENNReal.ofReal_ne_top (h_sum_hyp_258 i)
    _ ≤ ENNReal.ofReal (τ * m) * mass_2 (ball y₀ r) (fun z => ‖g i z * h i z‖ ^ 2) ((m : ℝ) • (w + τ • ψ)) := by
        rw [mul_assoc, mul_comm (mass_2 _ _ _)]
        gcongr

end Arithmetic2.Hyperbolic
