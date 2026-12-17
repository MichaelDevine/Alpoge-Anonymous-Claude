import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs2367.MeasureIntegrableNs24

variable {N : ℕ}

theorem analytic_of_complex_lem_9 {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (i : Fin N) :
    AnalyticAt ℝ (fun t => X t i) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt (X z)).comp hX).restrictScalars

theorem analytic_of_complex_lem_8 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => star (f t)) z :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf

theorem analytic_of_complex_lem_4 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).re) z :=
  (Complex.reCLM.analyticAt (f z)).comp hf

theorem analytic_of_complex_lem_12 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).im) z :=
  (Complex.imCLM.analyticAt (f z)).comp hf

theorem sum_eq_lem_254 (v : AuxStruct22 N) : aux_sym_1914 v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold aux_sym_1914; congr 1; ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem complex_eq_lem_744 (v : AuxStruct22 N) : (aux_sym_1914 v : ℂ) = star v ⬝ᵥ v := by
  unfold aux_sym_1914; simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  congr 1; ext i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

theorem analytic_of_complex_lem_3 {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : AnalyticAt ℂ X z) : AnalyticAt ℝ (fun t => aux_sym_1914 (X t)) z := by
  simp only [sum_eq_lem_254]
  have : (fun t => ∑ i, ((X t i).re ^ 2 + (X t i).im ^ 2)) = ∑ i, fun t => ((X t i).re ^ 2 + (X t i).im ^ 2) := by
    ext t; simp
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => ((analytic_of_complex_lem_4 (analytic_of_complex_lem_9 hX i)).pow 2).add ((analytic_of_complex_lem_12 (analytic_of_complex_lem_9 hX i)).pow 2)

theorem analytic_of_complex_lem {X V : ℂ → AuxStruct22 N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℝ (fun t => star (X t) ⬝ᵥ V t) z := by
  have : (fun t => star (X t) ⬝ᵥ V t) = ∑ i, fun t => star (X t i) * V t i := by
    ext t; simp [dotProduct]
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => (analytic_of_complex_lem_8 (analytic_of_complex_lem_9 hX i)).mul (analytic_of_complex_lem_9 hV i)

theorem aux_lt_lem_788 {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_1914 v := by
  unfold aux_sym_1914
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact aux_sym_6589 (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

def AuxNs914 (f : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ ‖f'‖ ≤ M

theorem AuxNs914.mul {f g : ℂ → ℂ} {z : ℂ} {Mf aux_sym_7326 : ℝ} (hf : AuxNs914 f z Mf) (hg : AuxNs914 g z aux_sym_7326) :
    AuxNs914 (fun t => f t * g t) z (‖f z‖ * aux_sym_7326 + ‖g z‖ * Mf) := by
  obtain ⟨f', hf', aux_sym_1319⟩ := hf
  obtain ⟨g', hg', aux_sym_6568⟩ := hg
  refine ⟨f z • g' + g z • f', hf'.mul hg', ?_⟩
  calc ‖f z • g' + g z • f'‖ ≤ ‖f z • g'‖ + ‖g z • f'‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖g'‖ + ‖g z‖ * ‖f'‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖f z‖ * aux_sym_7326 + ‖g z‖ * Mf := by gcongr

theorem AuxNs914.conj {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : AuxNs914 f z M) : AuxNs914 (fun t => star (f t)) z M := by
  obtain ⟨f', hf', aux_sym_1319⟩ := hf
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp f', ?_, ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf'
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) aux_sym_1319) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj]
    exact (f'.le_opNorm h).trans (by gcongr)

theorem AuxNs914.aux_sym_39 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} {M : ι → ℝ} (hf : ∀ i ∈ s, AuxNs914 (f i) z (M i)) :
    AuxNs914 (fun t => ∑ i ∈ s, f i t) z (∑ i ∈ s, M i) := by
  choose f' hf' aux_sym_1319 using hf
  refine ⟨∑ i ∈ s.attach, f' i.1 i.2, ?_, ?_⟩
  · have := HasFDerivAt.sum (u := s.attach) (A := fun i => f i.1) (A' := fun i => f' i.1 i.2)
      (x := z) (fun i _ => hf' i.1 i.2)
    convert this using 1
    ext t; simp only [Finset.sum_apply]; exact (Finset.sum_attach s (fun i => f i t)).symm
  · calc ‖∑ i ∈ s.attach, f' i.1 i.2‖ ≤ ∑ i ∈ s.attach, ‖f' i.1 i.2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, M i.1 := Finset.sum_le_sum fun i _ => aux_sym_1319 i.1 i.2
      _ = ∑ i ∈ s, M i := Finset.sum_attach s M


theorem AuxNs914.aux_decl_130 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : AuxNs914 f z M) (h0 : f z ≠ 0) :
    AuxNs914 (fun t => (f t)⁻¹) z (M / ‖f z‖ ^ 2) := by
  obtain ⟨f', hf', aux_sym_1319⟩ := hf
  have hd := ((hasFDerivAt_inv h0).restrictScalars ℝ).comp z hf'
  refine ⟨_, hd, ?_⟩
  have hp : 0 < ‖f z‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) aux_sym_1319) hp.le) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_neg, norm_inv, norm_pow]
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((f'.le_opNorm h).trans (by gcongr)) hp.le

theorem AuxNs914.apply {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (i : Fin N) :
    AuxNs914 (fun t => X t i) z ‖deriv X z‖ := by
  have h2 : HasDerivAt (fun t => X t i) (deriv X z i) z := hasDerivAt_pi.mp hX.hasDerivAt i
  refine ⟨_, h2.hasFDerivAt.restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  rw [mul_comm]; gcongr; exact norm_le_pi_norm (deriv X z) i

theorem AuxNs914.norm_le_of_complex_lem_61 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : AuxNs914 f z M) : ‖aux_sym_310 f z 1‖ ≤ M ∧ ‖aux_sym_1609 f z 1‖ ≤ M := by
  obtain ⟨f', hf', aux_sym_1319⟩ := hf
  have h1 : ‖f' 1‖ ≤ M := (f'.le_opNorm 1).trans (by simpa using aux_sym_1319)
  have h2 : ‖f' (I • (1 : ℂ))‖ ≤ M := (f'.le_opNorm _).trans (by simpa using aux_sym_1319)
  unfold aux_sym_310 aux_sym_1609; rw [hf'.fderiv]
  constructor
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 - I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 + I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith

theorem AuxNs914.mono {f : ℂ → ℂ} {z : ℂ} {M M' : ℝ} (hf : AuxNs914 f z M) (h : M ≤ M') : AuxNs914 f z M' := by
  obtain ⟨f', hf', aux_sym_1319⟩ := hf; exact ⟨f', hf', aux_sym_1319.trans h⟩

theorem norm_le_lem_191 (v : AuxStruct22 N) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  have h0 : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 v) ^ 2 := by gcongr
    _ = aux_sym_1914 v := Real.sq_sqrt h0

theorem AuxNs914.deriv_norm_of_complex_lem_2 {X V : ℂ → AuxStruct22 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_step_1663 : ‖X z‖ ≤ T) (h_step_43910 : ‖V z‖ ≤ T) :
    AuxNs914 (fun t => ∑ i, star (X t i) * V t i) z (N * T * (‖deriv X z‖ + ‖deriv V z‖)) := by
  refine (AuxNs914.aux_sym_39 Finset.univ fun i _ => (AuxNs914.apply hX i).conj.mul (AuxNs914.apply hV i)).mono ?_
  have : ∀ i ∈ Finset.univ, ‖star (X z i)‖ * ‖deriv V z‖ + ‖V z i‖ * ‖deriv X z‖ ≤
      T * (‖deriv X z‖ + ‖deriv V z‖) := by
    intro i _
    have a1 : ‖star (X z i)‖ ≤ T := by rw [norm_star]; exact (norm_le_pi_norm (X z) i).trans h_step_1663
    have a2 : ‖V z i‖ ≤ T := (norm_le_pi_norm (V z) i).trans h_step_43910
    nlinarith [norm_nonneg (deriv X z), norm_nonneg (deriv V z)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem complex_sum_lem_2 (X V : ℂ → AuxStruct22 N) :
    (fun t => star (X t) ⬝ᵥ V t / (aux_sym_1914 (X t) : ℂ)) =
      fun t => (∑ i, star (X t i) * V t i) * (∑ i, star (X t i) * X t i)⁻¹ := by
  funext t; rw [complex_eq_lem_744, div_eq_mul_inv]; rfl

theorem AuxNs914.complex_deriv_lem_5 {X V : ℂ → AuxStruct22 N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_step_1663 : ‖X z‖ ≤ T) (h_step_43910 : ‖V z‖ ≤ T) (h1 : 1 ≤ T * ‖X z‖) :
    AuxNs914 (fun t => star (X t) ⬝ᵥ V t / (aux_sym_1914 (X t) : ℂ)) z
      ((2 * N ^ 2 * T ^ 7 + N * T ^ 3) * (‖deriv X z‖ + ‖deriv V z‖)) := by
  rw [complex_sum_lem_2]
  have hT : 0 < T := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (X z)]
  have hρ : (∑ i, star (X z i) * X z i) = (aux_sym_1914 (X z) : ℂ) := by rw [complex_eq_lem_744]; rfl
  have hn : 1 / T ^ 2 ≤ aux_sym_1914 (X z) := by
    refine le_trans ?_ (norm_le_lem_191 _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (X z)]
  have hnp : 0 < aux_sym_1914 (X z) := lt_of_lt_of_le (by positivity) hn
  have h_step_54782 : ‖∑ i, star (X z i) * X z i‖ = aux_sym_1914 (X z) := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg hnp.le]
  have h_step_22640 : (∑ i, star (X z i) * X z i) ≠ 0 := by
    intro h; rw [h, norm_zero] at h_step_54782; linarith
  have hu := AuxNs914.deriv_norm_of_complex_lem_2 hX hV h_step_1663 h_step_43910
  have hr := (AuxNs914.deriv_norm_of_complex_lem_2 hX hX h_step_1663 h_step_1663).aux_decl_130 h_step_22640
  refine (hu.mul hr).mono ?_
  rw [h_step_54782, norm_inv, h_step_54782]
  have h_step_51652 : ‖∑ i, star (X z i) * V z i‖ ≤ N * T ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖star (X z i) * V z i‖ ≤ T ^ 2 := by
      intro i _
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((norm_le_pi_norm (X z) i).trans h_step_1663) ((norm_le_pi_norm (V z) i).trans h_step_43910)
        (norm_nonneg _) hT.le
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
  set a := ‖deriv X z‖
  set b := ‖deriv V z‖
  set ρ := aux_sym_1914 (X z)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hinv : ρ⁻¹ ≤ T ^ 2 := by
    rw [inv_le_comm₀ hnp (by positivity)]; simpa using hn
  have h_step_32498 : (ρ ^ 2)⁻¹ ≤ T ^ 4 := by
    rw [← inv_pow]; calc (ρ⁻¹) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : ‖∑ i, star (X z i) * V z i‖ * (N * T * (a + a) / ρ ^ 2) ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) := by
    rw [div_eq_mul_inv]
    have : N * T * (a + a) * (ρ ^ 2)⁻¹ ≤ N * T * (2 * a) * T ^ 4 := by
      rw [two_mul]; exact mul_le_mul_of_nonneg_left h_step_32498 (by positivity)
    exact mul_le_mul h_step_51652 this (by positivity) (by positivity)
  have e2 : ρ⁻¹ * (N * T * (a + b)) ≤ T ^ 2 * (N * T * (a + b)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  calc _ ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) + T ^ 2 * (N * T * (a + b)) := add_le_add e1 e2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hN) (pow_nonneg hT.le 7), mul_nonneg hN (pow_nonneg hT.le 3)]


theorem integrable_complex_lem_17 {X : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
  (((hX.deriv.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem integral_complex_le_lem_6 (N : ℕ) (T : ℝ) : ∃ C, ∀ (X V : ℂ → AuxStruct22 N), integralComplexDerivDef_12 T X → integralComplexDerivDef_12 T V →
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) →
    ∫ z in ball (0 : ℂ) 1, ‖aux_sym_310 (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) z 1‖ ^ 2 ≤ C ∧
    ∫ z in ball (0 : ℂ) 1, ‖aux_sym_1609 (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) z 1‖ ^ 2 ≤ C := by
  set K : ℝ := 2 * N ^ 2 * T ^ 7 + N * T ^ 3
  refine ⟨2 * K ^ 2 * (T + T), fun X V hX hV h1 => ?_⟩
  have aux_sym_2202 : ∀ z ∈ ball (0 : ℂ) 1,
      ‖aux_sym_310 (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ∧
      ‖aux_sym_1609 (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hb := (AuxNs914.complex_deriv_lem_5 ((hX.1 z hz').differentiableAt) ((hV.1 z hz').differentiableAt) (hX.2.1 z hz')
      (hV.2.1 z hz') (h1 z hz')).norm_le_of_complex_lem_61
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ K * (‖deriv X z‖ + ‖deriv V z‖) →
        w ^ 2 ≤ 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
      intro w hw hwK
      have hK : w ^ 2 ≤ (K * (‖deriv X z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ hw hwK 2
      nlinarith [sq_nonneg (K * (‖deriv X z‖ - ‖deriv V z‖))]
    exact ⟨key _ (norm_nonneg _) hb.1, key _ (norm_nonneg _) hb.2⟩
  have hint : Integrable (fun z => 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((integrable_complex_lem_17 hX.1).add (integrable_complex_lem_17 hV.1)).const_mul _
  have aux_sym_1515 : ∫ z in ball (0 : ℂ) 1, 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ≤ 2 * K ^ 2 * (T + T) := by
    rw [integral_const_mul, integral_add (integrable_complex_lem_17 hX.1) (integrable_complex_lem_17 hV.1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.2.2 hV.2.2) (by positivity)
  constructor
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) aux_sym_1515
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (aux_sym_2202 z hz).1)
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) aux_sym_1515
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (aux_sym_2202 z hz).2)


theorem dist_log_of_complex_lem {X V : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_step_54353 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) :
    AnalyticOnNhd ℝ (fun t => star (X t) ⬝ᵥ V t / aux_sym_1914 (X t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => aux_decl_566 (X t) (V t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => Real.log (aux_sym_1914 (X t))) (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hn := aux_lt_lem_788 (h_step_54353 z hz)
    exact (analytic_of_complex_lem (hX z hz) (hV z hz)).div ((Complex.ofRealCLM.analyticAt _).comp (analytic_of_complex_lem_3 (hX z hz)))
      (by exact_mod_cast hn.ne')
  · have hn := aux_lt_lem_788 (h_step_54353 z hz)
    have he : (fun t => aux_decl_566 (X t) (V t)) = fun t => (aux_sym_1914 (X t) * aux_sym_1914 (V t) -
        ((star (X t) ⬝ᵥ V t).re ^ 2 + (star (X t) ⬝ᵥ V t).im ^ 2)) / aux_sym_1914 (X t) ^ 2 := by
      funext t; unfold aux_decl_566; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he]
    have hd := analytic_of_complex_lem (hX z hz) (hV z hz)
    exact (((analytic_of_complex_lem_3 (hX z hz)).mul (analytic_of_complex_lem_3 (hV z hz))).sub (((analytic_of_complex_lem_4 hd).pow 2).add ((analytic_of_complex_lem_12 hd).pow 2))).div
      ((analytic_of_complex_lem_3 (hX z hz)).pow 2) (by positivity)
  · exact AnalyticAt.comp (g := Real.log) (f := fun t => aux_sym_1914 (X t)) (analyticAt_log (aux_lt_lem_788 (h_step_54353 z hz)))
      (analytic_of_complex_lem_3 (hX z hz))

end aux_sym_5167.AuxNs5459.AuxNs2367.MeasureIntegrableNs24
