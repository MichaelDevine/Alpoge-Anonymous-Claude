import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder ComplexConjugate

namespace Arithmetic2.Hyperbolic

variable {N : ℕ}

private lemma norm_sum_le_lem_82 (v : Space2 N) : matrixNormSumDef v ≤ N * ‖v‖ ^ 2 := by
  unfold matrixNormSumDef
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma norm_sum_le_lem_160 (u v : Space2 N) (h : u ⬝ᵥ v = 1) : 1 ≤ matrixNormSumDef u * matrixNormSumDef v := by
  have h1 : (1 : ℝ) ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc (1 : ℝ) = ‖u ⬝ᵥ v‖ := by simp [h]
      _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        unfold dotProduct; exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h3 : 0 ≤ ∑ i, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun i _ => by positivity
  unfold matrixNormSumDef; nlinarith

private lemma norm_le_lem_182 (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp [matrixNormSumDef, Finset.mul_sum, mul_pow]

private lemma integrable_prop_of_cont_lem_6 {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_deriv_eq_of_analytic_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  integrable_prop_of_cont_lem_6 (hf.deriv.continuousOn.norm.pow 2)

private lemma norm_le_of_analytic_lem_2 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {K : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ K) : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ K := by
  intro z hz
  have hd : DiffContOnCl ℂ f (ball 0 1) := by
    refine ⟨fun w hw => (hf w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball 0 one_ne_zero]; exact fun w hw => (hf w hw).continuousAt.continuousWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw => h w ?_) ?_
  · rwa [frontier_ball 0 one_ne_zero] at hw
  · rwa [closure_ball 0 one_ne_zero]

private lemma deriv_norm_le_of_analytic_lem_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℂ → ℂ} {f : ℂ → E}
    {a b A B : ℝ} (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hca : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c z‖ ≤ a) (hfb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b)
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2 ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hca 0 (mem_closedBall_self zero_le_one))
  have hb : 0 ≤ b := (norm_nonneg _).trans (hfb 0 (mem_closedBall_self zero_le_one))
  have hi := ((integrable_deriv_eq_of_analytic_lem hc).const_mul (b ^ 2)).add ((integrable_deriv_eq_of_analytic_lem hf).const_mul (a ^ 2))
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (b ^ 2 * ‖deriv c z‖ ^ 2 + a ^ 2 * ‖deriv f z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => c z • f z) z = c z • deriv f z + deriv c z • f z :=
          ((hc z hz').differentiableAt.hasDerivAt.smul (hf z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (c z • deriv f z) (deriv c z • f z)
        rw [norm_smul, norm_smul] at h1
        have h2 := mul_le_mul_of_nonneg_right (hca z hz') (norm_nonneg (deriv f z))
        have h3 := mul_le_mul_of_nonneg_left (hfb z hz') (norm_nonneg (deriv c z))
        have h4 := norm_nonneg (c z • deriv f z + deriv c z • f z)
        have h5 := pow_le_pow_left₀ h4 (h1.trans (add_le_add h2 h3)) 2
        nlinarith [sq_nonneg (a * ‖deriv f z‖ - ‖deriv c z‖ * b)]
    _ = 2 * ((b ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2) + a ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) := by
        rw [integral_const_mul, integral_add ((integrable_deriv_eq_of_analytic_lem hc).const_mul _)
          ((integrable_deriv_eq_of_analytic_lem hf).const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
        nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg b), mul_le_mul_of_nonneg_left hB (sq_nonneg a)]

private lemma deriv_norm_le_of_analytic_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} {A B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2 ≤ 2 * (A + B) := by
  have hi := (integrable_deriv_eq_of_analytic_lem hf).add (integrable_deriv_eq_of_analytic_lem hg)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (‖deriv f z‖ ^ 2 + ‖deriv g z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => f z + g z) z = deriv f z + deriv g z :=
          ((hf z hz').differentiableAt.hasDerivAt.add (hg z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (deriv f z) (deriv g z)
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]
    _ = 2 * ((∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2) := by
        rw [integral_const_mul, integral_add (integrable_deriv_eq_of_analytic_lem hf) (integrable_deriv_eq_of_analytic_lem hg)]
    _ ≤ 2 * (A + B) := by linarith

private lemma deriv_norm_le_of_analytic_lem_2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) (hP : ‖P‖ ≤ 1) {f : ℂ → E} {A : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => P (f z)) z‖ ^ 2 ≤ A := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    (integrable_deriv_eq_of_analytic_lem hf) ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))) hA
  have hd := (hf z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
  dsimp only
  have hd' : deriv (fun z => P (f z)) z = P (deriv f z) := (P.hasFDerivAt.comp_hasDerivAt z hd).deriv
  rw [hd']
  have h1 : ‖P (deriv f z)‖ ≤ ‖deriv f z‖ :=
    (P.le_opNorm _).trans (by nlinarith [norm_nonneg (deriv f z), norm_nonneg P])
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma deriv_norm_le_of_analytic_lem_8 {η : ℂ → ℂ} {K : ℝ} (hη : AnalyticOnNhd ℂ η (closedBall 0 1))
    (hK : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (η z)) z‖ ^ 2 ≤ K ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    ((integrable_deriv_eq_of_analytic_lem hη).const_mul _) ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun z hz => ?_))
  have hz' := ball_subset_closedBall hz
  dsimp only
  rw [((hη z hz').differentiableAt.hasDerivAt.cexp).deriv, norm_mul, mul_pow]
  gcongr
  exact hK z hz'


private lemma analytic_mem_lem (hL : IsAnalyticExistsPred2) {X : ℂ → Space2 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, X z ≠ 0) :
    ∃ η : ℂ → ℂ, AnalyticOnNhd ℂ η (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (exp (η z) • X z) = 1 := by
  have hsum : ∀ z, ∑ i, conj (X z i) * X z i = (matrixNormSumDef (X z) : ℂ) := by
    intro z; simp [matrixNormSumDef, Complex.conj_mul']
  have hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < matrixNormSumDef (X z) := by
    intro z hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg ‖X z j‖)
      (Finset.mem_univ i))
  have hf : AnalyticOnNhd ℝ (fun z => -Complex.log (∑ i, conj (X z i) * X z i)) (sphere 0 1) := by
    intro z hz
    have h_eq_hyp_8498 : AnalyticAt ℝ X z := (hX z (sphere_subset_closedBall hz)).restrictScalars
    have hs : AnalyticAt ℝ (fun t => ∑ i, conj (X t i) * X t i) z := by
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have hi : AnalyticAt ℝ (fun t => X t i) z :=
        ((ContinuousLinearMap.proj i : Space2 N →L[ℝ] ℂ).analyticAt _).comp h_eq_hyp_8498
      exact (((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).analyticAt _ |>.comp hi).mul hi
    have hmem : (∑ i, conj (X z i) * X z i) ∈ slitPlane := by
      rw [hsum]; exact ofReal_mem_slitPlane.mpr (hpos z hz)
    exact (AnalyticAt.comp (g := Complex.log) (f := fun t => ∑ i, conj (X t i) * X t i)
      (analyticAt_clog hmem).restrictScalars hs).neg
  obtain ⟨a, b, ha, hb, hab⟩ := hL _ hf
  refine ⟨fun z => (1 / 2 : ℂ) * (a z + b z), fun z hz => analyticAt_const.mul ((ha z hz).add (hb z hz)),
    fun z hz => ?_⟩
  have h1 := congrArg Complex.re (hab z hz)
  rw [hsum, ← Complex.ofReal_log (hpos z hz).le] at h1
  simp only [neg_re, ofReal_re, add_re, Complex.star_def, conj_re] at h1
  have h2 : matrixNormSumDef (exp ((1 / 2 : ℂ) * (a z + b z)) • X z)
      = Real.exp ((a z).re + (b z).re) * matrixNormSumDef (X z) := by
    simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_exp]
    congr 1
    rw [← Real.exp_nat_mul]; congr 1; simp
  rw [h2, ← h1, Real.exp_neg, Real.exp_log (hpos z hz)]
  exact inv_mul_cancel₀ (hpos z hz).ne'


private lemma deriv_sum_eq_lem_44 {Y : ℂ → Space2 N} {h : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z)
    (hh : AnalyticAt ℂ h z) (h_mem_hyp_2608 : Y z ≠ 0) :
    ContDiffAt ℝ 1 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z ∧
    derivDef_32 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z 1 =
      h z * ((∑ i, Y z i * conj (deriv Y z i)) / (matrixNormSumDef (Y z) : ℂ)) := by
  have hwz : ∑ i, conj (Y z i) * Y z i = (matrixNormSumDef (Y z) : ℂ) := by simp [matrixNormSumDef, Complex.conj_mul']
  have hpos : 0 < matrixNormSumDef (Y z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h_mem_hyp_2608
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩
  have h_mem_hyp_1360 : ∑ i, conj (Y z i) * Y z i ∈ slitPlane := by rw [hwz]; exact ofReal_mem_slitPlane.2 hpos
  have h_le_hyp_6506 : ∀ i, AnalyticAt ℂ (fun t => Y t i) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp hY
  have h_step_hyp_42136 : ∀ i, AnalyticAt ℝ (fun t => conj (Y t i)) z := fun i => by
    simpa [Function.comp_def] using ((conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp ((h_le_hyp_6506 i).restrictScalars (𝕜 := ℝ))
  have hwa : AnalyticAt ℝ (fun t => ∑ i, conj (Y t i) * Y t i) z :=
    Finset.analyticAt_fun_sum _ fun i _ => (h_step_hyp_42136 i).fun_mul ((h_le_hyp_6506 i).restrictScalars (𝕜 := ℝ))
  refine ⟨((((analyticAt_clog h_mem_hyp_1360).restrictScalars (𝕜 := ℝ)).comp (f := fun t => ∑ i, conj (Y t i) * Y t i) hwa).mul
    (hh.restrictScalars (𝕜 := ℝ))).contDiffAt, ?_⟩
  have h_finite_hyp_36 : ∀ i, HasFDerivAt (fun t => Y t i)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ) z := fun i =>
    ((hasDerivAt_pi.1 hY.differentiableAt.hasDerivAt) i).hasFDerivAt.restrictScalars ℝ
  have hcf : ∀ i, HasFDerivAt (fun t => conj (Y t i)) ((conjCLE : ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ)) z := fun i => by
    simpa [Function.comp_def] using (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (h_finite_hyp_36 i)
  have hw := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcf i).fun_mul (h_finite_hyp_36 i)
  have diff_on_diff_exists_lem_8 := (hasStrictDerivAt_log h_mem_hyp_1360).hasDerivAt.comp_hasFDerivAt z hw
  have hhf := (hh.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hg : HasFDerivAt (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) _ z := diff_on_diff_exists_lem_8.fun_mul hhf
  unfold derivDef_32
  rw [hg.fderiv]
  simp [hwz]
  have e1 : ∑ x, (conj (Y z x) * deriv Y z x + Y z x * conj (deriv Y z x)) =
      (∑ x, conj (Y z x) * deriv Y z x) + ∑ x, Y z x * conj (deriv Y z x) := Finset.sum_add_distrib
  have e2 : ∑ x, (conj (Y z x) * (I * deriv Y z x) + -(Y z x * (I * conj (deriv Y z x)))) =
      I * (∑ x, conj (Y z x) * deriv Y z x) - I * ∑ x, Y z x * conj (deriv Y z x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext; ring
  rw [e1, e2]
  linear_combination ((log (matrixNormSumDef (Y z) : ℂ) * deriv h z + h z * (matrixNormSumDef (Y z) : ℂ)⁻¹ *
    ((∑ x, conj (Y z x) * deriv Y z x) - ∑ x, Y z x * conj (deriv Y z x))) / 2) * I_sq


private lemma cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma tensor_liouville_lt_lem_26 {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < matrixNormSumDef v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_sum_eq_lem_24 (c a : ℂ) (x v : Space2 N) (hc : c ≠ 0) (hx : x ≠ 0) :
    matrixNormSumDef v / matrixNormSumDef x = matrixNormSumDef (c • (a • x + v)) / matrixNormSumDef (c • x) + ‖a‖ ^ 2 -
      2 * (a * ((∑ i, (c • x) i * conj ((c • (a • x + v)) i)) / (matrixNormSumDef (c • x) : ℂ))).re := by
  set S := ∑ i, x i * conj (a * x i + v i)
  have hsum : ∑ i, (c • x) i * conj ((c • (a • x + v)) i) = ((‖c‖ ^ 2 : ℝ) : ℂ) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul]
    rw [show c * x i * (conj c * conj (a * x i + v i)) = (c * conj c) * (x i * conj (a * x i + v i)) by ring,
      Complex.mul_conj']
    push_cast; ring
  have key : matrixNormSumDef v = matrixNormSumDef (a • x + v) + ‖a‖ ^ 2 * matrixNormSumDef x - 2 * (a * S).re := by
    simp only [matrixNormSumDef, S, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have norm_le_lem_26 : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have hx2 := tensor_liouville_lt_lem_26 hx
  have core_arithmetic_eq_of_has_deriv_lem_2 : (a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * matrixNormSumDef x : ℝ) : ℂ))).re = (a * S).re / matrixNormSumDef x := by
    rw [show a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * matrixNormSumDef x : ℝ) : ℂ)) = a * S / (matrixNormSumDef x : ℂ) by
      push_cast; field_simp]
    exact Complex.div_ofReal_re _ _
  rw [norm_le_lem_182, norm_le_lem_182, hsum, core_arithmetic_eq_of_has_deriv_lem_2, mul_div_mul_left _ _ norm_le_lem_26.ne', key]
  field_simp

private lemma deriv_norm_eq_of_analytic_lem (hG : IsLogNormIntegralMemPred) {X : ℂ → Space2 N} {η : ℂ → ℂ}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hη : AnalyticOnNhd ℂ η (closedBall 0 1)) (h1 : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (exp (η z) • X z) = 1) :
    derivIntegralDef X = derivIntegralDef (fun z => exp (η z) • X z) + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  set Y : ℂ → Space2 N := fun z => exp (η z) • X z with h_step_hyp_54166
  have h_step_hyp_52078 : AnalyticOnNhd ℂ Y (closedBall 0 1) := fun z hz => ((hη z hz).cexp).smul (hX z hz)
  have h_mem_hyp_2608 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ≠ 0 := fun z hz => smul_ne_zero (exp_ne_zero _) (h0 z hz)
  have h_step_hyp_55956 : ∀ z ∈ closedBall (0 : ℂ) 1, deriv Y z = exp (η z) • (deriv η z • X z + deriv X z) := by
    intro z hz
    have h_deg_mem_hyp_2 := (hη z hz).differentiableAt
    rw [show Y = (fun z => exp (η z)) • X from rfl, deriv_smul h_deg_mem_hyp_2.cexp (hX z hz).differentiableAt,
      deriv_cexp h_deg_mem_hyp_2, smul_add, smul_smul, add_comm]
  set r : ℂ → ℂ := fun z => (∑ i, Y z i * conj (deriv Y z i)) / (matrixNormSumDef (Y z) : ℂ) with hr
  have matrix_linear_exists_lem_288 : ∀ z ∈ closedBall (0 : ℂ) 1, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) =
      matrixNormSumDef (deriv Y z) / matrixNormSumDef (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re := by
    intro z hz
    simp only [hr, h_step_hyp_55956 z hz]
    exact norm_sum_eq_lem_24 _ _ _ _ (exp_ne_zero _) (h0 z hz)
  set g : ℂ → ℂ := fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * deriv η t with hg
  have hdb : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z ∧ derivDef_32 g z 1 = deriv η z * r z :=
    fun z hz => deriv_sum_eq_lem_44 (h_step_hyp_52078 z hz) (hη.deriv z hz) (h_mem_hyp_2608 z hz)
  have h_step_hyp_41202 : Real.circleAverage (fun z => g z * z) 0 1 = 0 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [abs_one] at hz
    have hs : ∑ i, conj (Y z i) * Y z i = ((matrixNormSumDef (Y z) : ℝ) : ℂ) := by
      simp [matrixNormSumDef, Complex.conj_mul']
    simp only [hg, hs]
    rw [show matrixNormSumDef (Y z) = 1 from h1 z hz]
    simp
  have witt_subspace_eq_zero_lem_174 : ∫ z in ball (0 : ℂ) 1, deriv η z * r z = 0 := by
    rw [← setIntegral_congr_fun measurableSet_ball fun z hz => (hdb z (ball_subset_closedBall hz)).2,
      hG.2 g fun z hz => (hdb z hz).1, h_step_hyp_41202, mul_zero]
  have h_exists_hyp_348 := h_step_hyp_52078.continuousOn
  have h_le_hyp_15186 : ∀ z ∈ closedBall (0 : ℂ) 1, matrixNormSumDef (Y z) ≠ 0 := fun z hz => (tensor_liouville_lt_lem_26 (h_mem_hyp_2608 z hz)).ne'
  have cF : ContinuousOn (fun z => matrixNormSumDef (deriv Y z) / matrixNormSumDef (Y z)) (closedBall 0 1) :=
    (cont_eq_lem_56.comp_continuousOn h_step_hyp_52078.deriv.continuousOn).div (cont_eq_lem_56.comp_continuousOn h_exists_hyp_348) h_le_hyp_15186
  have cG : ContinuousOn (fun z => ‖deriv η z‖ ^ 2) (closedBall 0 1) := hη.deriv.continuousOn.norm.pow 2
  have cH : ContinuousOn (fun z => deriv η z * r z) (closedBall 0 1) := by
    refine hη.deriv.continuousOn.mul (ContinuousOn.div ?_ ?_ fun z hz => by exact_mod_cast h_le_hyp_15186 z hz)
    · exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn h_exists_hyp_348).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn h_step_hyp_52078.deriv.continuousOn))
    · exact Complex.continuous_ofReal.comp_continuousOn (cont_eq_lem_56.comp_continuousOn h_exists_hyp_348)
  have h_step_hyp_48996 := integrable_prop_of_cont_lem_6 cF
  have h_mem_hyp_3874 := integrable_prop_of_cont_lem_6 cG
  have h_eq_hyp_4734 := integrable_prop_of_cont_lem_6 cH
  have iR := integrable_prop_of_cont_lem_6 (Complex.continuous_re.comp_continuousOn cH)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∫ z in ball (0 : ℂ) 1, (deriv η z * r z).re = 0 := by
    have := integral_re h_eq_hyp_4734
    simp only [RCLike.re_to_complex] at this
    rw [this, witt_subspace_eq_zero_lem_174, Complex.zero_re]
  calc derivIntegralDef X = ∫ z in ball (0 : ℂ) 1,
        (matrixNormSumDef (deriv Y z) / matrixNormSumDef (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re) :=
      setIntegral_congr_fun measurableSet_ball fun z hz => matrix_linear_exists_lem_288 z (ball_subset_closedBall hz)
    _ = derivIntegralDef Y + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
      rw [integral_sub, integral_add, integral_const_mul, core_arithmetic_eq_of_has_deriv_lem_2]
      · simp [derivIntegralDef]
      all_goals first | exact h_step_hyp_48996 | exact h_mem_hyp_3874 | exact h_step_hyp_48996.add h_mem_hyp_3874 | exact iR.const_mul 2


private lemma lin_indep_prop_lem_96 {k : ℕ} {F L : Fin k → Space2 N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun v => L a ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem convex_measure_eq_lem_6138 : IsCoreArithmeticEqPred1560 := by
  intro hG hC hL N n C T
  set K : ℝ := Real.sqrt N * T with h_step_hyp_26958
  set E₀ : ℝ := N ^ 2 * T ^ 3 with h_step_hyp_40588
  set T' : ℝ := max T (max (K * T) (max (2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T))
    (max (T + (K + 1) * T) (2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)))))) with hT'
  refine ⟨T', ?_⟩
  intro X B L hF
  obtain ⟨hfr, h_le_hyp_11880, h_step_hyp_18248, h_ne_zero_hyp_1758⟩ := hF
  have h_step_hyp_21172 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hT : 0 ≤ T := (norm_nonneg _).trans (h_le_hyp_11880.2.1 0 h_step_hyp_21172)
  have hK2 : K ^ 2 = N * T ^ 2 := by
    rw [h_step_hyp_26958, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hT
  have h_step_hyp_52550 : sphere (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have h_step_hyp_61424 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hfr z hz).1.1.1
  have h_sum_hyp_218 : ∀ z ∈ closedBall (0 : ℂ) 1, L z 0 ⬝ᵥ X z = 1 := fun z hz => by
    simpa using (hfr z hz).2 0 0
  have mvpoly_poly_ideal_exists_lem_42 : ∀ z ∈ closedBall (0 : ℂ) 1, matrixNormSumDef (X z) ≤ N * T ^ 2 := fun z hz =>
    (norm_sum_le_lem_82 _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h_le_hyp_11880.2.1 z hz) 2) (Nat.cast_nonneg _))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T ^ 2 * matrixNormSumDef (X z) := fun z hz => by
    refine (norm_sum_le_lem_160 _ _ (h_sum_hyp_218 z hz)).trans ?_
    refine mul_le_mul_of_nonneg_right ((norm_sum_le_lem_82 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ 0).trans (h_ne_zero_hyp_1758.2.1 z hz)) 2) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < matrixNormSumDef (X z) := fun z hz => by
    have := polynomial_rings_le_of_mvpoly_poly_lem_152 z hz
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg T)]
  obtain ⟨η, hη, h1⟩ := analytic_mem_lem hL h_le_hyp_11880.1 fun z hz => h_step_hyp_61424 z (h_step_hyp_52550 hz)
  have h_mem_hyp_3704 : ∀ z ∈ sphere (0 : ℂ) 1, ‖exp (η z)‖ ^ 2 * matrixNormSumDef (X z) = 1 := fun z hz => by
    rw [← norm_le_lem_182]; exact h1 z hz
  have h_mem_hyp_3860 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K := by
    refine norm_le_of_analytic_lem_2 (f := fun z => exp (η z)) (fun z hz => (hη z hz).cexp) fun z hz => ?_
    have h2 := h_mem_hyp_3704 z hz
    have h3 := polynomial_rings_le_of_mvpoly_poly_lem_152 z (h_step_hyp_52550 hz)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2]
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc (hpos z (h_step_hyp_52550 hz))]
  have h_mem_hyp_3404 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z)‖ ≤ K := by
    refine norm_le_of_analytic_lem_2 (f := fun z => exp (-η z)) (fun z hz => (hη z hz).neg.cexp) fun z hz => ?_
    have h2 := h_mem_hyp_3704 z hz
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2, Complex.exp_neg, norm_inv, inv_pow]
    rw [inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact h2)]
    exact mvpoly_poly_ideal_exists_lem_42 z (h_step_hyp_52550 hz)
  have abs_exists_lem_488 := deriv_norm_eq_of_analytic_lem hG h_le_hyp_11880.1 h_step_hyp_61424 hη h1
  have h_val_hyp_260 : 0 ≤ ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have h_le_hyp_8006 : 0 ≤ derivIntegralDef (fun z => exp (η z) • X z) :=
    setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (by unfold matrixNormSumDef; positivity) (by unfold matrixNormSumDef; positivity)
  have h_step_hyp_42726 : derivIntegralDef X ≤ E₀ := by
    have hint : IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
      integrable_prop_of_cont_lem_6 (h_le_hyp_11880.1.deriv.continuousOn.norm.pow 2)
    calc derivIntegralDef X ≤ ∫ z in ball (0 : ℂ) 1, ((N : ℝ) ^ 2 * T ^ 2) * ‖deriv X z‖ ^ 2 := by
          refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_ball fun z _ => ?_)
            (hint.const_mul _) (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
          · exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          · have hp := hpos z (ball_subset_closedBall hz)
            have hl := polynomial_rings_le_of_mvpoly_poly_lem_152 z (ball_subset_closedBall hz)
            have hd := norm_sum_le_lem_82 (deriv X z)
            rw [div_le_iff₀ hp]
            nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ N * ‖deriv X z‖ ^ 2)]
      _ = (N : ℝ) ^ 2 * T ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 := integral_const_mul _ _
      _ ≤ (N : ℝ) ^ 2 * T ^ 2 * T := mul_le_mul_of_nonneg_left h_le_hyp_11880.2.2 (by positivity)
      _ = E₀ := by rw [h_step_hyp_40588]; ring
  have hDE : ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 ≤ E₀ := by linarith
  have c1 : T ≤ T' := le_max_left _ _
  have c2 : K * T ≤ T' := (le_max_left _ _).trans (le_max_right _ _)
  have matrix_linear_eq_lem_12938 : 2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T) ≤ T' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have combinatoricsGraphDef_634 : T + (K + 1) * T ≤ T' :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have combinatoricsGraphDef_290 : 2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)) ≤ T' :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let Q : (Fin (n + 1) → Space2 N) →L[ℂ] (Fin (n + 1) → Space2 N) :=
    (ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) => Space2 N) 0).comp (ContinuousLinearMap.proj 0)
  have h_eq_hyp_7032 : ∀ v a, Q v a = if a = 0 then v 0 else 0 := fun v a => by
    by_cases ha : a = 0 <;> simp [Q, ha]
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
    rw [h_eq_hyp_7032]
    split_ifs with ha
    · subst ha; exact norm_le_pi_norm v 0
    · simp
  have h_mem_hyp_304 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b, (L z + (exp (-η z) - 1) • Q (L z)) a ⬝ᵥ
      (Fin.cons (exp (η z) • X z) (B z) : Fin (n + 1) → Space2 N) b = if a = b then 1 else 0 := by
    intro z hz a b
    have hd := (hfr z hz).2
    have e1 : exp (η z) * exp (-η z) = 1 := by rw [← Complex.exp_add]; simp
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · have h0 : L z 0 + (exp (-η z) - 1) • L z 0 = exp (-η z) • L z 0 := by rw [sub_smul, one_smul]; abel
      simp [h_eq_hyp_7032, h0, smul_dotProduct, dotProduct_smul, h_sum_hyp_218 z hz, e1]
    · have := hd 0 j.succ
      simp [(Fin.succ_ne_zero j).symm] at this
      simp [h_eq_hyp_7032, smul_dotProduct, this, (Fin.succ_ne_zero j).symm]
    · have := hd i.succ 0
      simp at this
      simp [h_eq_hyp_7032, dotProduct_smul, this]
    · simpa [h_eq_hyp_7032] using hd i.succ j.succ
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1,
      C.IsFrame (exp (η z) • X z) (Fin.cons (exp (η z) • X z) (B z)) := by
    intro z hz
    have hy := (hfr z hz).1
    have mvpoly_poly_supp_mem_lem_114 := ((hC N n C).2.2 (X z) hy.1).1 (exp (η z)) (Complex.exp_ne_zero _)
    refine ⟨mvpoly_poly_supp_mem_lem_114.1, fun a => ?_, lin_indep_prop_lem_96 (h_mem_hyp_304 z hz)⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · intro j
      have := mvpoly_poly_supp_mem_lem_114.2 (X z) (by simpa using hy.2.1 0) j
      simp only [Fin.cons_zero] at this ⊢
      rw [dotProduct_smul, this, smul_zero]
    · simpa using mvpoly_poly_supp_mem_lem_114.2 _ (hy.2.1 i.succ)
  have hm1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z) - 1‖ ≤ K + 1 := fun z hz =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h_mem_hyp_3404 z hz])
  have h_eq_hyp_9128 : AnalyticOnNhd ℂ (fun z => Q (L z)) (closedBall 0 1) := fun z hz =>
    (Q.analyticAt _).comp (h_ne_zero_hyp_1758.1 z hz)
  have hc : AnalyticOnNhd ℂ (fun z => exp (-η z) - 1) (closedBall 0 1) := fun z hz =>
    (hη z hz).neg.cexp.sub analyticAt_const
  have hdc : ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (-η z) - 1) z‖ ^ 2 ≤ K ^ 2 * E₀ := by
    simp only [deriv_sub_const]
    refine (deriv_norm_le_of_analytic_lem_8 (η := fun z => -η z) (fun z hz => (hη z hz).neg) h_mem_hyp_3404).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hDE) (sq_nonneg K)
    congr 1; funext z; rw [show (fun z => -η z) = -η from rfl, deriv.neg, norm_neg]
  refine ⟨η, fun z => L z + (exp (-η z) - 1) • Q (L z), hη,
    ⟨fun z hz => ⟨hframe z hz, h_mem_hyp_304 z hz⟩, ⟨fun z hz => (hη z hz).cexp.smul (h_le_hyp_11880.1 z hz), fun z hz => ?_, ?_⟩,
      ⟨h_step_hyp_18248.1, fun z hz => (h_step_hyp_18248.2.1 z hz).trans c1, h_step_hyp_18248.2.2.trans c1⟩,
      ⟨fun z hz => (h_ne_zero_hyp_1758.1 z hz).add ((hc z hz).smul (h_eq_hyp_9128 z hz)), fun z hz => ?_, ?_⟩⟩, h1, by linarith⟩
  · rw [norm_smul]
    exact (mul_le_mul (h_mem_hyp_3860 z hz) (h_le_hyp_11880.2.1 z hz) (norm_nonneg _) hK).trans c2
  · refine (deriv_norm_le_of_analytic_lem_6 (fun z hz => (hη z hz).cexp) h_le_hyp_11880.1 h_mem_hyp_3860 h_le_hyp_11880.2.1 ?_ h_le_hyp_11880.2.2).trans matrix_linear_eq_lem_12938
    exact (deriv_norm_le_of_analytic_lem_8 hη h_mem_hyp_3860).trans (mul_le_mul_of_nonneg_left hDE (sq_nonneg K))
  · refine (norm_add_le _ _).trans (le_trans ?_ combinatoricsGraphDef_634)
    rw [norm_smul]
    gcongr
    · exact h_ne_zero_hyp_1758.2.1 z hz
    · exact hm1 z hz
    · exact (Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (h_ne_zero_hyp_1758.2.1 z hz))
  · refine (deriv_norm_le_of_analytic_lem_4 h_ne_zero_hyp_1758.1 (fun z hz => (hc z hz).smul (h_eq_hyp_9128 z hz)) h_ne_zero_hyp_1758.2.2
      (deriv_norm_le_of_analytic_lem_6 hc h_eq_hyp_9128 hm1 (fun z hz => (Q.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (h_ne_zero_hyp_1758.2.1 z hz))) hdc
        (deriv_norm_le_of_analytic_lem_2 Q hQ h_ne_zero_hyp_1758.1 h_ne_zero_hyp_1758.2.2))).trans combinatoricsGraphDef_290

end Arithmetic2.Hyperbolic
