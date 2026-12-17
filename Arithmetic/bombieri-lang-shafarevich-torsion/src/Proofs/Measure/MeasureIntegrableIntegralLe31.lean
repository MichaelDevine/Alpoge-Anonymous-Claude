import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder ComplexConjugate

namespace aux_sym_5167.AuxNs5459

variable {N : ℕ}

private lemma norm_le_lem_159 (v : AuxStruct22 N) : aux_sym_1914 v ≤ N * ‖v‖ ^ 2 := by
  unfold aux_sym_1914
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma aux_le_lem_10569 (u v : AuxStruct22 N) (h : u ⬝ᵥ v = 1) : 1 ≤ aux_sym_1914 u * aux_sym_1914 v := by
  have h1 : (1 : ℝ) ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc (1 : ℝ) = ‖u ⬝ᵥ v‖ := by simp [h]
      _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        unfold dotProduct; exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h3 : 0 ≤ ∑ i, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun i _ => by positivity
  unfold aux_sym_1914; nlinarith

private lemma aux_eq_lem_2454 (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp [aux_sym_1914, Finset.mul_sum, mul_pow]

private lemma integrable_dist_of_complex_lem {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_deriv_of_complex_lem_5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  integrable_dist_of_complex_lem (hf.deriv.continuousOn.norm.pow 2)

private lemma complex_dist_le_lem {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {K : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ K) : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ K := by
  intro z hz
  have hd : DiffContOnCl ℂ f (ball 0 1) := by
    refine ⟨fun w hw => (hf w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball 0 one_ne_zero]; exact fun w hw => (hf w hw).continuousAt.continuousWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw => h w ?_) ?_
  · rwa [frontier_ball 0 one_ne_zero] at hw
  · rwa [closure_ball 0 one_ne_zero]

private lemma integral_complex_le_lem_15 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℂ → ℂ} {f : ℂ → E}
    {a b A B : ℝ} (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hca : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c z‖ ≤ a) (hfb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b)
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2 ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hca 0 (mem_closedBall_self zero_le_one))
  have hb : 0 ≤ b := (norm_nonneg _).trans (hfb 0 (mem_closedBall_self zero_le_one))
  have hi := ((integrable_deriv_of_complex_lem_5 hc).const_mul (b ^ 2)).add ((integrable_deriv_of_complex_lem_5 hf).const_mul (a ^ 2))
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
        rw [integral_const_mul, integral_add ((integrable_deriv_of_complex_lem_5 hc).const_mul _)
          ((integrable_deriv_of_complex_lem_5 hf).const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
        nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg b), mul_le_mul_of_nonneg_left hB (sq_nonneg a)]

private lemma integral_complex_le_lem_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} {A B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2 ≤ 2 * (A + B) := by
  have hi := (integrable_deriv_of_complex_lem_5 hf).add (integrable_deriv_of_complex_lem_5 hg)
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
        rw [integral_const_mul, integral_add (integrable_deriv_of_complex_lem_5 hf) (integrable_deriv_of_complex_lem_5 hg)]
    _ ≤ 2 * (A + B) := by linarith

private lemma integral_complex_le_lem_8 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) (hP : ‖P‖ ≤ 1) {f : ℂ → E} {A : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => P (f z)) z‖ ^ 2 ≤ A := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    (integrable_deriv_of_complex_lem_5 hf) ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))) hA
  have hd := (hf z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
  dsimp only
  have hd' : deriv (fun z => P (f z)) z = P (deriv f z) := (P.hasFDerivAt.comp_hasDerivAt z hd).deriv
  rw [hd']
  have h1 : ‖P (deriv f z)‖ ≤ ‖deriv f z‖ :=
    (P.le_opNorm _).trans (by nlinarith [norm_nonneg (deriv f z), norm_nonneg P])
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma integral_complex_le_lem_17 {η : ℂ → ℂ} {K : ℝ} (hη : AnalyticOnNhd ℂ η (closedBall 0 1))
    (hK : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (η z)) z‖ ^ 2 ≤ K ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    ((integrable_deriv_of_complex_lem_5 hη).const_mul _) ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun z hz => ?_))
  have hz' := ball_subset_closedBall hz
  dsimp only
  rw [((hη z hz').differentiableAt.hasDerivAt.cexp).deriv, norm_mul, mul_pow]
  gcongr
  exact hK z hz'


private lemma complex_dist_eq_lem (hL : complexDistDef_6) {X : ℂ → AuxStruct22 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, X z ≠ 0) :
    ∃ η : ℂ → ℂ, AnalyticOnNhd ℂ η (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (exp (η z) • X z) = 1 := by
  have hsum : ∀ z, ∑ i, conj (X z i) * X z i = (aux_sym_1914 (X z) : ℂ) := by
    intro z; simp [aux_sym_1914, Complex.conj_mul']
  have hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < aux_sym_1914 (X z) := by
    intro z hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg ‖X z j‖)
      (Finset.mem_univ i))
  have hf : AnalyticOnNhd ℝ (fun z => -Complex.log (∑ i, conj (X z i) * X z i)) (sphere 0 1) := by
    intro z hz
    have h_step_48588 : AnalyticAt ℝ X z := (hX z (sphere_subset_closedBall hz)).restrictScalars
    have hs : AnalyticAt ℝ (fun t => ∑ i, conj (X t i) * X t i) z := by
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have hi : AnalyticAt ℝ (fun t => X t i) z :=
        ((ContinuousLinearMap.proj i : AuxStruct22 N →L[ℝ] ℂ).analyticAt _).comp h_step_48588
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
  have h2 : aux_sym_1914 (exp ((1 / 2 : ℂ) * (a z + b z)) • X z)
      = Real.exp ((a z).re + (b z).re) * aux_sym_1914 (X z) := by
    simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_exp]
    congr 1
    rw [← Real.exp_nat_mul]; congr 1; simp
  rw [h2, ← h1, Real.exp_neg, Real.exp_log (hpos z hz)]
  exact inv_mul_cancel₀ (hpos z hz).ne'


private lemma complex_deriv_of_analytic_lem_4 {Y : ℂ → AuxStruct22 N} {h : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z)
    (hh : AnalyticAt ℂ h z) (h_step_33655 : Y z ≠ 0) :
    ContDiffAt ℝ 1 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z ∧
    aux_sym_1609 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z 1 =
      h z * ((∑ i, Y z i * conj (deriv Y z i)) / (aux_sym_1914 (Y z) : ℂ)) := by
  have hwz : ∑ i, conj (Y z i) * Y z i = (aux_sym_1914 (Y z) : ℂ) := by simp [aux_sym_1914, Complex.conj_mul']
  have hpos : 0 < aux_sym_1914 (Y z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h_step_33655
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩
  have h_step_16580 : ∑ i, conj (Y z i) * Y z i ∈ slitPlane := by rw [hwz]; exact ofReal_mem_slitPlane.2 hpos
  have h_step_23325 : ∀ i, AnalyticAt ℂ (fun t => Y t i) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp hY
  have h_step_37165 : ∀ i, AnalyticAt ℝ (fun t => conj (Y t i)) z := fun i => by
    simpa [Function.comp_def] using ((conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp ((h_step_23325 i).restrictScalars (𝕜 := ℝ))
  have hwa : AnalyticAt ℝ (fun t => ∑ i, conj (Y t i) * Y t i) z :=
    Finset.analyticAt_fun_sum _ fun i _ => (h_step_37165 i).fun_mul ((h_step_23325 i).restrictScalars (𝕜 := ℝ))
  refine ⟨((((analyticAt_clog h_step_16580).restrictScalars (𝕜 := ℝ)).comp (f := fun t => ∑ i, conj (Y t i) * Y t i) hwa).mul
    (hh.restrictScalars (𝕜 := ℝ))).contDiffAt, ?_⟩
  have h_step_10042 : ∀ i, HasFDerivAt (fun t => Y t i)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ) z := fun i =>
    ((hasDerivAt_pi.1 hY.differentiableAt.hasDerivAt) i).hasFDerivAt.restrictScalars ℝ
  have hcf : ∀ i, HasFDerivAt (fun t => conj (Y t i)) ((conjCLE : ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ)) z := fun i => by
    simpa [Function.comp_def] using (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (h_step_10042 i)
  have hw := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcf i).fun_mul (h_step_10042 i)
  have aux_sym_5417 := (hasStrictDerivAt_log h_step_16580).hasDerivAt.comp_hasFDerivAt z hw
  have hhf := (hh.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hg : HasFDerivAt (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) _ z := aux_sym_5417.fun_mul hhf
  unfold aux_sym_1609
  rw [hg.fderiv]
  simp [hwz]
  have e1 : ∑ x, (conj (Y z x) * deriv Y z x + Y z x * conj (deriv Y z x)) =
      (∑ x, conj (Y z x) * deriv Y z x) + ∑ x, Y z x * conj (deriv Y z x) := Finset.sum_add_distrib
  have e2 : ∑ x, (conj (Y z x) * (I * deriv Y z x) + -(Y z x * (I * conj (deriv Y z x)))) =
      I * (∑ x, conj (Y z x) * deriv Y z x) - I * ∑ x, Y z x * conj (deriv Y z x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext; ring
  rw [e1, e2]
  linear_combination ((log (aux_sym_1914 (Y z) : ℂ) * deriv h z + h z * (aux_sym_1914 (Y z) : ℂ)⁻¹ *
    ((∑ x, conj (Y z x) * deriv Y z x) - ∑ x, Y z x * conj (deriv Y z x))) / 2) * I_sq


private lemma continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma aux_lt_lem_788 {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_1914 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 aux_sym_6589
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma complex_norm_eq_lem_54 (c a : ℂ) (x v : AuxStruct22 N) (hc : c ≠ 0) (hx : x ≠ 0) :
    aux_sym_1914 v / aux_sym_1914 x = aux_sym_1914 (c • (a • x + v)) / aux_sym_1914 (c • x) + ‖a‖ ^ 2 -
      2 * (a * ((∑ i, (c • x) i * conj ((c • (a • x + v)) i)) / (aux_sym_1914 (c • x) : ℂ))).re := by
  set S := ∑ i, x i * conj (a * x i + v i)
  have hsum : ∑ i, (c • x) i * conj ((c • (a • x + v)) i) = ((‖c‖ ^ 2 : ℝ) : ℂ) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul]
    rw [show c * x i * (conj c * conj (a * x i + v i)) = (c * conj c) * (x i * conj (a * x i + v i)) by ring,
      Complex.mul_conj']
    push_cast; ring
  have key : aux_sym_1914 v = aux_sym_1914 (a • x + v) + ‖a‖ ^ 2 * aux_sym_1914 x - 2 * (a * S).re := by
    simp only [aux_sym_1914, S, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have aux_sym_514 : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have hx2 := aux_lt_lem_788 hx
  have aux_sym_8919 : (a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * aux_sym_1914 x : ℝ) : ℂ))).re = (a * S).re / aux_sym_1914 x := by
    rw [show a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * aux_sym_1914 x : ℝ) : ℂ)) = a * S / (aux_sym_1914 x : ℂ) by
      push_cast; field_simp]
    exact Complex.div_ofReal_re _ _
  rw [aux_eq_lem_2454, aux_eq_lem_2454, hsum, aux_sym_8919, mul_div_mul_left _ _ aux_sym_514.ne', key]
  field_simp

private lemma integral_complex_eq_lem_2 (hG : integralComplexDistDef) {X : ℂ → AuxStruct22 N} {η : ℂ → ℂ}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hη : AnalyticOnNhd ℂ η (closedBall 0 1)) (h1 : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (exp (η z) • X z) = 1) :
    aux_sym_1195 X = aux_sym_1195 (fun z => exp (η z) • X z) + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  set Y : ℂ → AuxStruct22 N := fun z => exp (η z) • X z with h_step_47949
  have h_step_46113 : AnalyticOnNhd ℂ Y (closedBall 0 1) := fun z hz => ((hη z hz).cexp).smul (hX z hz)
  have h_step_33655 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ≠ 0 := fun z hz => smul_ne_zero (exp_ne_zero _) (h0 z hz)
  have h_step_49554 : ∀ z ∈ closedBall (0 : ℂ) 1, deriv Y z = exp (η z) • (deriv η z • X z + deriv X z) := by
    intro z hz
    have h_step_13322 := (hη z hz).differentiableAt
    rw [show Y = (fun z => exp (η z)) • X from rfl, deriv_smul h_step_13322.cexp (hX z hz).differentiableAt,
      deriv_cexp h_step_13322, smul_add, smul_smul, add_comm]
  set r : ℂ → ℂ := fun z => (∑ i, Y z i * conj (deriv Y z i)) / (aux_sym_1914 (Y z) : ℂ) with hr
  have aux_sym_2202 : ∀ z ∈ closedBall (0 : ℂ) 1, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) =
      aux_sym_1914 (deriv Y z) / aux_sym_1914 (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re := by
    intro z hz
    simp only [hr, h_step_49554 z hz]
    exact complex_norm_eq_lem_54 _ _ _ _ (exp_ne_zero _) (h0 z hz)
  set g : ℂ → ℂ := fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * deriv η t with hg
  have hdb : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z ∧ aux_sym_1609 g z 1 = deriv η z * r z :=
    fun z hz => complex_deriv_of_analytic_lem_4 (h_step_46113 z hz) (hη.deriv z hz) (h_step_33655 z hz)
  have h_step_36366 : Real.circleAverage (fun z => g z * z) 0 1 = 0 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [abs_one] at hz
    have hs : ∑ i, conj (Y z i) * Y z i = ((aux_sym_1914 (Y z) : ℝ) : ℂ) := by
      simp [aux_sym_1914, Complex.conj_mul']
    simp only [hg, hs]
    rw [show aux_sym_1914 (Y z) = 1 from h1 z hz]
    simp
  have aux_sym_6647 : ∫ z in ball (0 : ℂ) 1, deriv η z * r z = 0 := by
    rw [← setIntegral_congr_fun measurableSet_ball fun z hz => (hdb z (ball_subset_closedBall hz)).2,
      hG.2 g fun z hz => (hdb z hz).1, h_step_36366, mul_zero]
  have h_step_43800 := h_step_46113.continuousOn
  have h_step_55190 : ∀ z ∈ closedBall (0 : ℂ) 1, aux_sym_1914 (Y z) ≠ 0 := fun z hz => (aux_lt_lem_788 (h_step_33655 z hz)).ne'
  have cF : ContinuousOn (fun z => aux_sym_1914 (deriv Y z) / aux_sym_1914 (Y z)) (closedBall 0 1) :=
    (continuous_lem_26.comp_continuousOn h_step_46113.deriv.continuousOn).div (continuous_lem_26.comp_continuousOn h_step_43800) h_step_55190
  have cG : ContinuousOn (fun z => ‖deriv η z‖ ^ 2) (closedBall 0 1) := hη.deriv.continuousOn.norm.pow 2
  have cH : ContinuousOn (fun z => deriv η z * r z) (closedBall 0 1) := by
    refine hη.deriv.continuousOn.mul (ContinuousOn.div ?_ ?_ fun z hz => by exact_mod_cast h_step_55190 z hz)
    · exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn h_step_43800).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn h_step_46113.deriv.continuousOn))
    · exact Complex.continuous_ofReal.comp_continuousOn (continuous_lem_26.comp_continuousOn h_step_43800)
  have h_step_43354 := integrable_dist_of_complex_lem cF
  have h_step_49723 := integrable_dist_of_complex_lem cG
  have h_step_27446 := integrable_dist_of_complex_lem cH
  have iR := integrable_dist_of_complex_lem (Complex.continuous_re.comp_continuousOn cH)
  have aux_sym_8919 : ∫ z in ball (0 : ℂ) 1, (deriv η z * r z).re = 0 := by
    have := integral_re h_step_27446
    simp only [RCLike.re_to_complex] at this
    rw [this, aux_sym_6647, Complex.zero_re]
  calc aux_sym_1195 X = ∫ z in ball (0 : ℂ) 1,
        (aux_sym_1914 (deriv Y z) / aux_sym_1914 (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re) :=
      setIntegral_congr_fun measurableSet_ball fun z hz => aux_sym_2202 z (ball_subset_closedBall hz)
    _ = aux_sym_1195 Y + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
      rw [integral_sub, integral_add, integral_const_mul, aux_sym_8919]
      · simp [aux_sym_1195]
      all_goals first | exact h_step_43354 | exact h_step_49723 | exact h_step_43354.add h_step_49723 | exact iR.const_mul 2


private lemma lin_indep_lem_67 {k : ℕ} {F L : Fin k → AuxStruct22 N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun v => L a ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem aux_lem_26842 : auxDef_7399 := by
  intro hG hC hL N n C T
  set K : ℝ := Real.sqrt N * T with h_step_23840
  set E₀ : ℝ := N ^ 2 * T ^ 3 with h_step_35869
  set T' : ℝ := max T (max (K * T) (max (2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T))
    (max (T + (K + 1) * T) (2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)))))) with hT'
  refine ⟨T', ?_⟩
  intro X B L hF
  obtain ⟨hfr, h_step_42629, h_step_16121, h_step_47151⟩ := hF
  have h_step_18726 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hT : 0 ≤ T := (norm_nonneg _).trans (h_step_42629.2.1 0 h_step_18726)
  have hK2 : K ^ 2 = N * T ^ 2 := by
    rw [h_step_23840, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hT
  have h_step_46513 : sphere (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have h_step_54353 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hfr z hz).1.1.1
  have h_step_35907 : ∀ z ∈ closedBall (0 : ℂ) 1, L z 0 ⬝ᵥ X z = 1 := fun z hz => by
    simpa using (hfr z hz).2 0 0
  have aux_sym_10764 : ∀ z ∈ closedBall (0 : ℂ) 1, aux_sym_1914 (X z) ≤ N * T ^ 2 := fun z hz =>
    (norm_le_lem_159 _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h_step_42629.2.1 z hz) 2) (Nat.cast_nonneg _))
  have aux_sym_8976 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T ^ 2 * aux_sym_1914 (X z) := fun z hz => by
    refine (aux_le_lem_10569 _ _ (h_step_35907 z hz)).trans ?_
    refine mul_le_mul_of_nonneg_right ((norm_le_lem_159 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ 0).trans (h_step_47151.2.1 z hz)) 2) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < aux_sym_1914 (X z) := fun z hz => by
    have := aux_sym_8976 z hz
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg T)]
  obtain ⟨η, hη, h1⟩ := complex_dist_eq_lem hL h_step_42629.1 fun z hz => h_step_54353 z (h_step_46513 hz)
  have h_step_47510 : ∀ z ∈ sphere (0 : ℂ) 1, ‖exp (η z)‖ ^ 2 * aux_sym_1914 (X z) = 1 := fun z hz => by
    rw [← aux_eq_lem_2454]; exact h1 z hz
  have h_step_49438 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K := by
    refine complex_dist_le_lem (f := fun z => exp (η z)) (fun z hz => (hη z hz).cexp) fun z hz => ?_
    have h2 := h_step_47510 z hz
    have h3 := aux_sym_8976 z (h_step_46513 hz)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2]
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc (hpos z (h_step_46513 hz))]
  have h_step_44308 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z)‖ ≤ K := by
    refine complex_dist_le_lem (f := fun z => exp (-η z)) (fun z hz => (hη z hz).neg.cexp) fun z hz => ?_
    have h2 := h_step_47510 z hz
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2, Complex.exp_neg, norm_inv, inv_pow]
    rw [inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact h2)]
    exact aux_sym_10764 z (h_step_46513 hz)
  have aux_sym_9403 := integral_complex_eq_lem_2 hG h_step_42629.1 h_step_54353 hη h1
  have h_step_41802 : 0 ≤ ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have h_step_28703 : 0 ≤ aux_sym_1195 (fun z => exp (η z) • X z) :=
    setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (by unfold aux_sym_1914; positivity) (by unfold aux_sym_1914; positivity)
  have h_step_37732 : aux_sym_1195 X ≤ E₀ := by
    have hint : IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
      integrable_dist_of_complex_lem (h_step_42629.1.deriv.continuousOn.norm.pow 2)
    calc aux_sym_1195 X ≤ ∫ z in ball (0 : ℂ) 1, ((N : ℝ) ^ 2 * T ^ 2) * ‖deriv X z‖ ^ 2 := by
          refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_ball fun z _ => ?_)
            (hint.const_mul _) (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
          · exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          · have hp := hpos z (ball_subset_closedBall hz)
            have hl := aux_sym_8976 z (ball_subset_closedBall hz)
            have hd := norm_le_lem_159 (deriv X z)
            rw [div_le_iff₀ hp]
            nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ N * ‖deriv X z‖ ^ 2)]
      _ = (N : ℝ) ^ 2 * T ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 := integral_const_mul _ _
      _ ≤ (N : ℝ) ^ 2 * T ^ 2 * T := mul_le_mul_of_nonneg_left h_step_42629.2.2 (by positivity)
      _ = E₀ := by rw [h_step_35869]; ring
  have hDE : ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 ≤ E₀ := by linarith
  have c1 : T ≤ T' := le_max_left _ _
  have c2 : K * T ≤ T' := (le_max_left _ _).trans (le_max_right _ _)
  have aux_sym_10146 : 2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T) ≤ T' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have aux_sym_10046 : T + (K + 1) * T ≤ T' :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have aux_sym_4544 : 2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)) ≤ T' :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let Q : (Fin (n + 1) → AuxStruct22 N) →L[ℂ] (Fin (n + 1) → AuxStruct22 N) :=
    (ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) => AuxStruct22 N) 0).comp (ContinuousLinearMap.proj 0)
  have h_step_40344 : ∀ v a, Q v a = if a = 0 then v 0 else 0 := fun v a => by
    by_cases ha : a = 0 <;> simp [Q, ha]
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
    rw [h_step_40344]
    split_ifs with ha
    · subst ha; exact norm_le_pi_norm v 0
    · simp
  have h_step_3351 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b, (L z + (exp (-η z) - 1) • Q (L z)) a ⬝ᵥ
      (Fin.cons (exp (η z) • X z) (B z) : Fin (n + 1) → AuxStruct22 N) b = if a = b then 1 else 0 := by
    intro z hz a b
    have hd := (hfr z hz).2
    have e1 : exp (η z) * exp (-η z) = 1 := by rw [← Complex.exp_add]; simp
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · have h0 : L z 0 + (exp (-η z) - 1) • L z 0 = exp (-η z) • L z 0 := by rw [sub_smul, one_smul]; abel
      simp [h_step_40344, h0, smul_dotProduct, dotProduct_smul, h_step_35907 z hz, e1]
    · have := hd 0 j.succ
      simp [(Fin.succ_ne_zero j).symm] at this
      simp [h_step_40344, smul_dotProduct, this, (Fin.succ_ne_zero j).symm]
    · have := hd i.succ 0
      simp at this
      simp [h_step_40344, dotProduct_smul, this]
    · simpa [h_step_40344] using hd i.succ j.succ
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1,
      C.AuxNs564 (exp (η z) • X z) (Fin.cons (exp (η z) • X z) (B z)) := by
    intro z hz
    have hy := (hfr z hz).1
    have aux_sym_9897 := ((hC N n C).2.2 (X z) hy.1).1 (exp (η z)) (Complex.exp_ne_zero _)
    refine ⟨aux_sym_9897.1, fun a => ?_, lin_indep_lem_67 (h_step_3351 z hz)⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · intro j
      have := aux_sym_9897.2 (X z) (by simpa using hy.2.1 0) j
      simp only [Fin.cons_zero] at this ⊢
      rw [dotProduct_smul, this, smul_zero]
    · simpa using aux_sym_9897.2 _ (hy.2.1 i.succ)
  have hm1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z) - 1‖ ≤ K + 1 := fun z hz =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h_step_44308 z hz])
  have h_step_52295 : AnalyticOnNhd ℂ (fun z => Q (L z)) (closedBall 0 1) := fun z hz =>
    (Q.analyticAt _).comp (h_step_47151.1 z hz)
  have hc : AnalyticOnNhd ℂ (fun z => exp (-η z) - 1) (closedBall 0 1) := fun z hz =>
    (hη z hz).neg.cexp.sub analyticAt_const
  have hdc : ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (-η z) - 1) z‖ ^ 2 ≤ K ^ 2 * E₀ := by
    simp only [deriv_sub_const]
    refine (integral_complex_le_lem_17 (η := fun z => -η z) (fun z hz => (hη z hz).neg) h_step_44308).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hDE) (sq_nonneg K)
    congr 1; funext z; rw [show (fun z => -η z) = -η from rfl, deriv.neg, norm_neg]
  refine ⟨η, fun z => L z + (exp (-η z) - 1) • Q (L z), hη,
    ⟨fun z hz => ⟨hframe z hz, h_step_3351 z hz⟩, ⟨fun z hz => (hη z hz).cexp.smul (h_step_42629.1 z hz), fun z hz => ?_, ?_⟩,
      ⟨h_step_16121.1, fun z hz => (h_step_16121.2.1 z hz).trans c1, h_step_16121.2.2.trans c1⟩,
      ⟨fun z hz => (h_step_47151.1 z hz).add ((hc z hz).smul (h_step_52295 z hz)), fun z hz => ?_, ?_⟩⟩, h1, by linarith⟩
  · rw [norm_smul]
    exact (mul_le_mul (h_step_49438 z hz) (h_step_42629.2.1 z hz) (norm_nonneg _) hK).trans c2
  · refine (integral_complex_le_lem_15 (fun z hz => (hη z hz).cexp) h_step_42629.1 h_step_49438 h_step_42629.2.1 ?_ h_step_42629.2.2).trans aux_sym_10146
    exact (integral_complex_le_lem_17 hη h_step_49438).trans (mul_le_mul_of_nonneg_left hDE (sq_nonneg K))
  · refine (norm_add_le _ _).trans (le_trans ?_ aux_sym_10046)
    rw [norm_smul]
    gcongr
    · exact h_step_47151.2.1 z hz
    · exact hm1 z hz
    · exact (Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (h_step_47151.2.1 z hz))
  · refine (integral_complex_le_lem_11 h_step_47151.1 (fun z hz => (hc z hz).smul (h_step_52295 z hz)) h_step_47151.2.2
      (integral_complex_le_lem_15 hc h_step_52295 hm1 (fun z hz => (Q.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (h_step_47151.2.1 z hz))) hdc
        (integral_complex_le_lem_8 Q hQ h_step_47151.1 h_step_47151.2.2))).trans aux_sym_4544

end aux_sym_5167.AuxNs5459
