import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs740.ConvexMeasureNs1264

variable {N : ℕ}

theorem convex_measure_eq_lem_5684 {X : ℂ → Space2 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (i : Fin N) :
    AnalyticAt ℝ (fun t => X t i) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt (X z)).comp hX).restrictScalars

theorem cont_eq_lem_302 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => star (f t)) z :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf

theorem convex_measure_eq_lem_2940 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).re) z :=
  (Complex.reCLM.analyticAt (f z)).comp hf

theorem sum_eq_lem_2598 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).im) z :=
  (Complex.imCLM.analyticAt (f z)).comp hf

theorem sum_eq_lem_744 (v : Space2 N) : matrixNormSumDef v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold matrixNormSumDef; congr 1; ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem convex_measure_eq_lem_7596 (v : Space2 N) : (matrixNormSumDef v : ℂ) = star v ⬝ᵥ v := by
  unfold matrixNormSumDef; simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  congr 1; ext i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

theorem sum_eq_lem_952 {X : ℂ → Space2 N} {z : ℂ} (hX : AnalyticAt ℂ X z) : AnalyticAt ℝ (fun t => matrixNormSumDef (X t)) z := by
  simp only [sum_eq_lem_744]
  have : (fun t => ∑ i, ((X t i).re ^ 2 + (X t i).im ^ 2)) = ∑ i, fun t => ((X t i).re ^ 2 + (X t i).im ^ 2) := by
    ext t; simp
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => ((convex_measure_eq_lem_2940 (convex_measure_eq_lem_5684 hX i)).pow 2).add ((sum_eq_lem_2598 (convex_measure_eq_lem_5684 hX i)).pow 2)

theorem convex_measure_eq_lem_1836 {X V : ℂ → Space2 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℝ (fun t => star (X t) ⬝ᵥ V t) z := by
  have : (fun t => star (X t) ⬝ᵥ V t) = ∑ i, fun t => star (X t i) * V t i := by
    ext t; simp [dotProduct]
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => (cont_eq_lem_302 (convex_measure_eq_lem_5684 hX i)).mul (convex_measure_eq_lem_5684 hV i)

theorem tensor_liouville_lt_lem_26 {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < matrixNormSumDef v := by
  unfold matrixNormSumDef
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact core_arithmetic_eq_lem_15176 (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

def ConvexMeasureNs216 (f : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ ‖f'‖ ≤ M

theorem ConvexMeasureNs216.mul {f g : ℂ → ℂ} {z : ℂ} {Mf MatrixLinearNs1858 : ℝ} (hf : ConvexMeasureNs216 f z Mf) (hg : ConvexMeasureNs216 g z MatrixLinearNs1858) :
    ConvexMeasureNs216 (fun t => f t * g t) z (‖f z‖ * MatrixLinearNs1858 + ‖g z‖ * Mf) := by
  obtain ⟨f', hf', sum_exists_of_lin_indep_lem⟩ := hf
  obtain ⟨g', hg', matrix_linear_eq_lem_8260⟩ := hg
  refine ⟨f z • g' + g z • f', hf'.mul hg', ?_⟩
  calc ‖f z • g' + g z • f'‖ ≤ ‖f z • g'‖ + ‖g z • f'‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖g'‖ + ‖g z‖ * ‖f'‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖f z‖ * MatrixLinearNs1858 + ‖g z‖ * Mf := by gcongr

theorem ConvexMeasureNs216.conj {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : ConvexMeasureNs216 f z M) : ConvexMeasureNs216 (fun t => star (f t)) z M := by
  obtain ⟨f', hf', sum_exists_of_lin_indep_lem⟩ := hf
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp f', ?_, ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf'
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) sum_exists_of_lin_indep_lem) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj]
    exact (f'.le_opNorm h).trans (by gcongr)

theorem ConvexMeasureNs216.core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} {M : ι → ℝ} (hf : ∀ i ∈ s, ConvexMeasureNs216 (f i) z (M i)) :
    ConvexMeasureNs216 (fun t => ∑ i ∈ s, f i t) z (∑ i ∈ s, M i) := by
  choose f' hf' sum_exists_of_lin_indep_lem using hf
  refine ⟨∑ i ∈ s.attach, f' i.1 i.2, ?_, ?_⟩
  · have := HasFDerivAt.sum (u := s.attach) (A := fun i => f i.1) (A' := fun i => f' i.1 i.2)
      (x := z) (fun i _ => hf' i.1 i.2)
    convert this using 1
    ext t; simp only [Finset.sum_apply]; exact (Finset.sum_attach s (fun i => f i t)).symm
  · calc ‖∑ i ∈ s.attach, f' i.1 i.2‖ ≤ ∑ i ∈ s.attach, ‖f' i.1 i.2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, M i.1 := Finset.sum_le_sum fun i _ => sum_exists_of_lin_indep_lem i.1 i.2
      _ = ∑ i ∈ s, M i := Finset.sum_attach s M


theorem ConvexMeasureNs216.core_arithmetic_eq_lem_90 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : ConvexMeasureNs216 f z M) (h0 : f z ≠ 0) :
    ConvexMeasureNs216 (fun t => (f t)⁻¹) z (M / ‖f z‖ ^ 2) := by
  obtain ⟨f', hf', sum_exists_of_lin_indep_lem⟩ := hf
  have hd := ((hasFDerivAt_inv h0).restrictScalars ℝ).comp z hf'
  refine ⟨_, hd, ?_⟩
  have hp : 0 < ‖f z‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) sum_exists_of_lin_indep_lem) hp.le) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_neg, norm_inv, norm_pow]
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((f'.le_opNorm h).trans (by gcongr)) hp.le

theorem ConvexMeasureNs216.apply {X : ℂ → Space2 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (i : Fin N) :
    ConvexMeasureNs216 (fun t => X t i) z ‖deriv X z‖ := by
  have h2 : HasDerivAt (fun t => X t i) (deriv X z i) z := hasDerivAt_pi.mp hX.hasDerivAt i
  refine ⟨_, h2.hasFDerivAt.restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  rw [mul_comm]; gcongr; exact norm_le_pi_norm (deriv X z) i

theorem ConvexMeasureNs216.norm_le_lem_348 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : ConvexMeasureNs216 f z M) : ‖derivDef_8 f z 1‖ ≤ M ∧ ‖derivDef_32 f z 1‖ ≤ M := by
  obtain ⟨f', hf', sum_exists_of_lin_indep_lem⟩ := hf
  have h1 : ‖f' 1‖ ≤ M := (f'.le_opNorm 1).trans (by simpa using sum_exists_of_lin_indep_lem)
  have h2 : ‖f' (I • (1 : ℂ))‖ ≤ M := (f'.le_opNorm _).trans (by simpa using sum_exists_of_lin_indep_lem)
  unfold derivDef_8 derivDef_32; rw [hf'.fderiv]
  constructor
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 - I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 + I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith

theorem ConvexMeasureNs216.mono {f : ℂ → ℂ} {z : ℂ} {M M' : ℝ} (hf : ConvexMeasureNs216 f z M) (h : M ≤ M') : ConvexMeasureNs216 f z M' := by
  obtain ⟨f', hf', sum_exists_of_lin_indep_lem⟩ := hf; exact ⟨f', hf', sum_exists_of_lin_indep_lem.trans h⟩

theorem sqrt_norm_le_lem_6 (v : Space2 N) : ‖v‖ ^ 2 ≤ matrixNormSumDef v := by
  have h0 : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (matrixNormSumDef v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef v) ^ 2 := by gcongr
    _ = matrixNormSumDef v := Real.sq_sqrt h0

theorem ConvexMeasureNs216.deriv_norm_eq_of_diff_lem_2 {X V : ℂ → Space2 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_le_hyp_470 : ‖X z‖ ≤ T) (h_mem_hyp_3372 : ‖V z‖ ≤ T) :
    ConvexMeasureNs216 (fun t => ∑ i, star (X t i) * V t i) z (N * T * (‖deriv X z‖ + ‖deriv V z‖)) := by
  refine (ConvexMeasureNs216.core_arithmetic_prop_lem_8 Finset.univ fun i _ => (ConvexMeasureNs216.apply hX i).conj.mul (ConvexMeasureNs216.apply hV i)).mono ?_
  have : ∀ i ∈ Finset.univ, ‖star (X z i)‖ * ‖deriv V z‖ + ‖V z i‖ * ‖deriv X z‖ ≤
      T * (‖deriv X z‖ + ‖deriv V z‖) := by
    intro i _
    have a1 : ‖star (X z i)‖ ≤ T := by rw [norm_star]; exact (norm_le_pi_norm (X z) i).trans h_le_hyp_470
    have a2 : ‖V z i‖ ≤ T := (norm_le_pi_norm (V z) i).trans h_mem_hyp_3372
    nlinarith [norm_nonneg (deriv X z), norm_nonneg (deriv V z)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem sum_eq_lem_92 (X V : ℂ → Space2 N) :
    (fun t => star (X t) ⬝ᵥ V t / (matrixNormSumDef (X t) : ℂ)) =
      fun t => (∑ i, star (X t i) * V t i) * (∑ i, star (X t i) * X t i)⁻¹ := by
  funext t; rw [convex_measure_eq_lem_7596, div_eq_mul_inv]; rfl

theorem ConvexMeasureNs216.deriv_norm_eq_of_diff_lem {X V : ℂ → Space2 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_le_hyp_470 : ‖X z‖ ≤ T) (h_mem_hyp_3372 : ‖V z‖ ≤ T) (h1 : 1 ≤ T * ‖X z‖) :
    ConvexMeasureNs216 (fun t => star (X t) ⬝ᵥ V t / (matrixNormSumDef (X t) : ℂ)) z
      ((2 * N ^ 2 * T ^ 7 + N * T ^ 3) * (‖deriv X z‖ + ‖deriv V z‖)) := by
  rw [sum_eq_lem_92]
  have hT : 0 < T := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (X z)]
  have hρ : (∑ i, star (X z i) * X z i) = (matrixNormSumDef (X z) : ℂ) := by rw [convex_measure_eq_lem_7596]; rfl
  have hn : 1 / T ^ 2 ≤ matrixNormSumDef (X z) := by
    refine le_trans ?_ (sqrt_norm_le_lem_6 _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (X z)]
  have hnp : 0 < matrixNormSumDef (X z) := lt_of_lt_of_le (by positivity) hn
  have h_norm_hyp_176 : ‖∑ i, star (X z i) * X z i‖ = matrixNormSumDef (X z) := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg hnp.le]
  have h_lt_hyp_894 : (∑ i, star (X z i) * X z i) ≠ 0 := by
    intro h; rw [h, norm_zero] at h_norm_hyp_176; linarith
  have hu := ConvexMeasureNs216.deriv_norm_eq_of_diff_lem_2 hX hV h_le_hyp_470 h_mem_hyp_3372
  have hr := (ConvexMeasureNs216.deriv_norm_eq_of_diff_lem_2 hX hX h_le_hyp_470 h_le_hyp_470).core_arithmetic_eq_lem_90 h_lt_hyp_894
  refine (hu.mul hr).mono ?_
  rw [h_norm_hyp_176, norm_inv, h_norm_hyp_176]
  have h_nat_deg_hyp_74 : ‖∑ i, star (X z i) * V z i‖ ≤ N * T ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖star (X z i) * V z i‖ ≤ T ^ 2 := by
      intro i _
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((norm_le_pi_norm (X z) i).trans h_le_hyp_470) ((norm_le_pi_norm (V z) i).trans h_mem_hyp_3372)
        (norm_nonneg _) hT.le
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
  set a := ‖deriv X z‖
  set b := ‖deriv V z‖
  set ρ := matrixNormSumDef (X z)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hinv : ρ⁻¹ ≤ T ^ 2 := by
    rw [inv_le_comm₀ hnp (by positivity)]; simpa using hn
  have h_le_hyp_9106 : (ρ ^ 2)⁻¹ ≤ T ^ 4 := by
    rw [← inv_pow]; calc (ρ⁻¹) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : ‖∑ i, star (X z i) * V z i‖ * (N * T * (a + a) / ρ ^ 2) ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) := by
    rw [div_eq_mul_inv]
    have : N * T * (a + a) * (ρ ^ 2)⁻¹ ≤ N * T * (2 * a) * T ^ 4 := by
      rw [two_mul]; exact mul_le_mul_of_nonneg_left h_le_hyp_9106 (by positivity)
    exact mul_le_mul h_nat_deg_hyp_74 this (by positivity) (by positivity)
  have e2 : ρ⁻¹ * (N * T * (a + b)) ≤ T ^ 2 * (N * T * (a + b)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  calc _ ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) + T ^ 2 * (N * T * (a + b)) := add_le_add e1 e2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hN) (pow_nonneg hT.le 7), mul_nonneg hN (pow_nonneg hT.le 3)]


theorem integrable_deriv_eq_of_analytic_lem_6 {X : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
  (((hX.deriv.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem norm_integral_exists_lem (N : ℕ) (T : ℝ) : ∃ C, ∀ (X V : ℂ → Space2 N), IsAnalyticDerivNormLePred T X → IsAnalyticDerivNormLePred T V →
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) →
    ∫ z in ball (0 : ℂ) 1, ‖derivDef_8 (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) z 1‖ ^ 2 ≤ C ∧
    ∫ z in ball (0 : ℂ) 1, ‖derivDef_32 (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) z 1‖ ^ 2 ≤ C := by
  set K : ℝ := 2 * N ^ 2 * T ^ 7 + N * T ^ 3
  refine ⟨2 * K ^ 2 * (T + T), fun X V hX hV h1 => ?_⟩
  have matrix_linear_exists_lem_288 : ∀ z ∈ ball (0 : ℂ) 1,
      ‖derivDef_8 (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ∧
      ‖derivDef_32 (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hb := (ConvexMeasureNs216.deriv_norm_eq_of_diff_lem ((hX.1 z hz').differentiableAt) ((hV.1 z hz').differentiableAt) (hX.2.1 z hz')
      (hV.2.1 z hz') (h1 z hz')).norm_le_lem_348
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ K * (‖deriv X z‖ + ‖deriv V z‖) →
        w ^ 2 ≤ 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
      intro w hw hwK
      have hK : w ^ 2 ≤ (K * (‖deriv X z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ hw hwK 2
      nlinarith [sq_nonneg (K * (‖deriv X z‖ - ‖deriv V z‖))]
    exact ⟨key _ (norm_nonneg _) hb.1, key _ (norm_nonneg _) hb.2⟩
  have hint : Integrable (fun z => 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((integrable_deriv_eq_of_analytic_lem_6 hX.1).add (integrable_deriv_eq_of_analytic_lem_6 hV.1)).const_mul _
  have zmodDef_48 : ∫ z in ball (0 : ℂ) 1, 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ≤ 2 * K ^ 2 * (T + T) := by
    rw [integral_const_mul, integral_add (integrable_deriv_eq_of_analytic_lem_6 hX.1) (integrable_deriv_eq_of_analytic_lem_6 hV.1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.2.2 hV.2.2) (by positivity)
  constructor
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) zmodDef_48
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (matrix_linear_exists_lem_288 z hz).1)
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) zmodDef_48
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (matrix_linear_exists_lem_288 z hz).2)


theorem analytic_log_eq_lem {X V : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_step_hyp_61424 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) :
    AnalyticOnNhd ℝ (fun t => star (X t) ⬝ᵥ V t / matrixNormSumDef (X t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => matrixNormDef (X t) (V t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => Real.log (matrixNormSumDef (X t))) (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hn := tensor_liouville_lt_lem_26 (h_step_hyp_61424 z hz)
    exact (convex_measure_eq_lem_1836 (hX z hz) (hV z hz)).div ((Complex.ofRealCLM.analyticAt _).comp (sum_eq_lem_952 (hX z hz)))
      (by exact_mod_cast hn.ne')
  · have hn := tensor_liouville_lt_lem_26 (h_step_hyp_61424 z hz)
    have he : (fun t => matrixNormDef (X t) (V t)) = fun t => (matrixNormSumDef (X t) * matrixNormSumDef (V t) -
        ((star (X t) ⬝ᵥ V t).re ^ 2 + (star (X t) ⬝ᵥ V t).im ^ 2)) / matrixNormSumDef (X t) ^ 2 := by
      funext t; unfold matrixNormDef; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he]
    have hd := convex_measure_eq_lem_1836 (hX z hz) (hV z hz)
    exact (((sum_eq_lem_952 (hX z hz)).mul (sum_eq_lem_952 (hV z hz))).sub (((convex_measure_eq_lem_2940 hd).pow 2).add ((sum_eq_lem_2598 hd).pow 2))).div
      ((sum_eq_lem_952 (hX z hz)).pow 2) (by positivity)
  · exact AnalyticAt.comp (g := Real.log) (f := fun t => matrixNormSumDef (X t)) (analyticAt_log (tensor_liouville_lt_lem_26 (h_step_hyp_61424 z hz)))
      (sum_eq_lem_952 (hX z hz))

end Arithmetic2.Hyperbolic.ConvexMeasureNs740.ConvexMeasureNs1264
