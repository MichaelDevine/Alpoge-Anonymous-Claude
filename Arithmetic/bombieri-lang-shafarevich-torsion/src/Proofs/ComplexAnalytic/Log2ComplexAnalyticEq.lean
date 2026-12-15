import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private lemma complex_analytic_eq_lem_514 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    derivDef_60 (fun z => f z + a * h z) y v = derivDef_60 f y v + a * derivDef_60 h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h_step_hyp_26740 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, h_step_hyp_26740] with z hfz h_step_hyp_52662
    rw [fderiv_fun_add hfz (h_step_hyp_52662.const_mul a), fderiv_const_mul h_step_hyp_52662]
  have artin_galois_eq_lem_6832 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_step_hyp_60666 : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_diff_hyp_62 : DifferentiableAt ℝ (fun z => a • fderiv ℝ h z) y := h_step_hyp_60666.const_smul a
  unfold derivDef_60
  rw [heq.fderiv_eq, fderiv_fun_add artin_galois_eq_lem_6832 h_diff_hyp_62, fderiv_fun_const_smul h_step_hyp_60666]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma complex_analytic_eq_lem_344 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : derivDef_60 f y v = derivDef_60 h y v := by
  unfold derivDef_60
  rw [hfh.fderiv.fderiv_eq]

private lemma tensor_liouville_eq_lem_874 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    derivDef_60 (fun z => f z + b) y v = derivDef_60 f y v := by
  unfold derivDef_60
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma complex_analytic_eq_lem_470 {k : ℕ} : ContDiff ℝ ∞ (matrixMatrixDef_4 : (Fin k → Space2 N) → ℝ) := by
  have hE : ∀ a b : Fin k, ContDiff ℝ ∞ fun B : Fin k → Space2 N => star (B a) ⬝ᵥ B b := by
    intro a b
    simp only [dotProduct]
    refine ContDiff.sum fun i _ => ?_
    refine ContDiff.mul ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun B : Fin k → Space2 N => B a i :=
        (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Space2 N) a)
      exact (Complex.conjCLE.contDiff).comp h1
    · exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (Space2 N) b)
  have diff_det_eq_of_matrix_lem_6 : ContDiff ℝ ∞ fun B : Fin k → Space2 N => (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => ?_
    refine ContDiff.const_smul _ ?_
    exact contDiff_prod fun i _ => hE _ _
  exact Complex.reCLM.contDiff.comp diff_det_eq_of_matrix_lem_6

private lemma cont_eq_lem_50 : ContDiff ℝ ∞ (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma complex_analytic_prop_of_analytic_lem_4 {χ : Space2 n → Space2 N} {U : Set (Space2 n)} (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) {t : Space2 n} (ht : t ∈ U) : AnalyticAt ℂ (derivDef_128 χ) t := by
  rw [show derivDef_128 χ = fun x i => derivDef_128 χ x i from rfl, analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [derivDef_128] using hχ t ht
  · have h1 : AnalyticAt ℂ (fderiv ℂ χ) t := hχ.fderiv_of_isOpen hU t ht
    have h2 : AnalyticAt ℂ (fun x => (ContinuousLinearMap.apply ℂ (Space2 N) (convexMeasureDef_898 j)) (fderiv ℂ χ x)) t :=
      (ContinuousLinearMap.apply ℂ (Space2 N) (convexMeasureDef_898 j)).analyticAt _ |>.comp h1
    simpa [derivDef_128] using h2

private lemma log_norm_eq_zero_lem (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : AnalyticAt ℂ g y) (hy : g y ≠ 0) (v : E) :
    derivDef_60 (fun z => Real.log (‖g z‖ ^ 2)) y v = 0 := by
  set G : E → Space2 1 := fun z _ => g z with h_step_hyp_17858
  have h_mem_hyp_530 : AnalyticAt ℂ G y := analyticAt_pi_iff.2 fun _ => hg
  have coeff_ne_zero_of_val_lem : G y ≠ 0 := fun h => hy (congrFun h 0)
  have h_step_hyp_41780 : ContDiff ℝ 2 (matrixNormSumDef : Space2 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : matrixNormSumDef (G y) ≠ 0 := by simp [matrixNormSumDef, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (matrixNormSumDef x)) (G y) := h_step_hyp_41780.contDiffAt.log hpos
  have h_eq_hyp_9734 : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : Space2 1 => Real.log (matrixNormSumDef x)) ∘ G := by
    funext z; simp [matrixNormSumDef, G]
  rw [h_eq_hyp_9734, hL.2.1 E (Space2 1) (fun x => Real.log (matrixNormSumDef x)) G y v hcd h_mem_hyp_530, ((hG 1 0).2 (G y) coeff_ne_zero_of_val_lem).2 _ |>.1]
  simp only [matrixNormDef, matrixNormSumDef, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring


private lemma mvpoly_poly_eq_lem_776 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Space2 N} {x : E}
    (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (f s) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hf i)

private lemma sum_eq_of_mvpoly_poly_lem_66 {R P m : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N)
    (a : Fin m → ℂ) (c : Fin m → Space2 R) : schemes_curves_prop_lem_8 σ y (∑ k, a k • c k) = ∑ k, a k • schemes_curves_prop_lem_8 σ y (c k) := by
  funext l
  simp only [schemes_curves_prop_lem_8, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma matrix_linear_eq_lem_5894 (C : Pair N n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E → Space2 N} {c : E → Fin n → Space2 C.R} {x : E} (hX : AnalyticAt ℂ X x) (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun s => C.mvpolyPolyCoeffDef (X s) (c s)) x := by
  rw [analyticAt_pi_iff]
  intro b
  rw [analyticAt_pi_iff]
  intro a
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa [Pair.mvpolyPolyCoeffDef] using mvpoly_poly_eq_lem_776 hX (C.euler a)
  · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ, schemes_curves_prop_lem_8]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (mvpoly_poly_eq_lem_776 hX _)

private lemma det_norm_eq_of_matrix_lem (hG : CoreArithmeticStruct482) (C : Pair N n) {y : Space2 N} {c : Fin n → Space2 C.R}
    (D : Space2 n →L[ℂ] Space2 N) (hc : C.LinearRecurrenceNs4 y c) (hD : ∀ j, schemes_curves_prop_lem_8 C.field y (c j) = D (convexMeasureDef_898 j))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.LinearRecurrenceNs4 y (fun j => ∑ k, M j k • c k) ∧ (∀ j, schemes_curves_prop_lem_8 C.field y (∑ k, M j k • c k) = D (M j)) ∧
      matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := by
  have h_step_hyp_44440 : ∀ i, D (M i) = ∑ k, M i k • D (convexMeasureDef_898 k) := by
    intro i
    have : M i = ∑ k, M i k • convexMeasureDef_898 k := by
      ext l
      simp [convexMeasureDef_898, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have h_step_hyp_57016 : C.mvpolyPolyCoeffDef y (fun j => ∑ k, M j k • c k) = fun a => ∑ b, M' a b • C.mvpolyPolyCoeffDef y c b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', Pair.mvpolyPolyCoeffDef, Fin.sum_univ_succ]
    · simp [M', Pair.mvpolyPolyCoeffDef, Fin.sum_univ_succ, sum_eq_of_mvpoly_poly_lem_66]
  have diff_det_eq_of_matrix_lem_6 : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, matrixLinearDef_1242⟩ := (hG C.P (n + 1)).1 (C.mvpolyPolyCoeffDef y c)
  have h_step_hyp_9926 : matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := by
    rw [h_step_hyp_57016, matrixLinearDef_1242 M', diff_det_eq_of_matrix_lem_6]
  refine ⟨⟨hc.1, ?_⟩, fun j => ?_, h_step_hyp_9926⟩
  · have h0 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := hpos.2 hc.2
    have prop_fld_1538 : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG C.P (n + 1)).1 _).2.1.1 (by rw [h_step_hyp_9926]; positivity)
  · rw [sum_eq_of_mvpoly_poly_lem_66, h_step_hyp_44440]
    simp only [hD]

private lemma complex_analytic_le_lem_58 {C : MatrixLinearClassesNs N n} {δ D : ℝ} {z : Space2 N} (hD : ∀ φ, C.IsMatrixLinearMemPred60 δ φ → -D ≤ φ z)
    {φ : Space2 N → ℝ} (hφ : C.IsMatrixLinearMemPred60 δ φ) : C.IsAbsExistsPred38 δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma complex_analytic_le_lem_6 (hS : IsCompactEventuallyPred2) {C : MatrixLinearClassesNs N n} {δ D : ℝ} (hn : 0 < n) {z : Space2 N}
    (hD : ∀ φ, C.IsMatrixLinearMemPred60 δ φ → -D ≤ φ z) : -D ≤ C.IsAbsExistsPred38 δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma complex_analytic_exists_lem_102 (hS : IsCompactEventuallyPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ} (hn : 0 < n) (z : Space2 N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.IsMatrixLinearMemPred60 δ φ ∧ φ z < C.IsAbsExistsPred38 δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.IsMatrixLinearMemPred60 δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩


private def complexAnalyticDef_94 (C : Pair N n) (δ : ℝ) (χ : Space2 n → Space2 N) (c : Space2 n → Fin n → Space2 C.R)
    (g : Space2 n → ℂ) (s : Space2 n) : ℝ :=
  (1 + δ) * Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ s) (c s))) - ((n + 1) * (C.k + 1) - δ) * Real.log (matrixNormSumDef (χ s)) -
    (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  unfold matrixNormSumDef
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩

private lemma complex_analytic_prop_of_analytic_lem_10 (hG : CoreArithmeticStruct482) {C : Pair N n} {δ : ℝ} {U : Set (Space2 n)}
    {χ : Space2 n → Space2 N} {c : Space2 n → Fin n → Space2 C.R} {g : Space2 n → ℂ} (hχ : AnalyticOnNhd ℂ χ U)
    (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U) {s : Space2 n} (hs : s ∈ U)
    (hb : C.LinearRecurrenceNs4 (χ s) (c s)) (hgs : g s ≠ 0) : ContDiffAt ℝ ∞ (complexAnalyticDef_94 C δ χ c g) s := by
  have hV : ContDiffAt ℝ ∞ (fun s => C.mvpolyPolyCoeffDef (χ s) (c s)) s :=
    ((matrix_linear_eq_lem_5894 C (hχ s hs) (hc s hs)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h_poly_hyp_80 : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h_step_hyp_9926 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ s) (c s)) := ((hG C.P (n + 1)).1 _).2.1.2 hb.2
  have h_step_hyp_41780 : 0 < matrixNormSumDef (χ s) := tensor_liouville_lt_lem_26 hb.1.1
  unfold complexAnalyticDef_94
  exact ((contDiffAt_const.mul ((complex_analytic_eq_lem_470.contDiffAt.comp s hV).log h_step_hyp_9926.ne')).sub
    (contDiffAt_const.mul ((cont_eq_lem_50.contDiffAt.comp s hX).log h_step_hyp_41780.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s h_poly_hyp_80).log (by simp [hgs])))

private lemma complex_analytic_prop_of_analytic_lem (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {U : Set (Space2 n)} {χ : Space2 n → Space2 N} {c : Space2 n → Fin n → Space2 C.R} {g : Space2 n → ℂ}
    (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.LinearRecurrenceNs4 (χ t) (c t) ∧ g t ≠ 0) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ)
    {ψ' : Space2 n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : Space2 n} (ht₀ : t₀ ∈ U)
    (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + complexAnalyticDef_94 C.toPair δ χ c g s = ψ' s) (v : Space2 n) :
    C.sum_eq_lem_32 δ φ (χ t₀) (fderiv ℂ χ t₀ v) = derivDef_60 ψ' t₀ v := by
  set L : ℂ → Space2 n := fun ζ => t₀ + ζ • v with h_log_abs_hyp_20
  have h_mem_hyp_2302 : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h_le_hyp_4022 : L 0 = t₀ := by simp [h_log_abs_hyp_20]
  have h_eq_hyp_5348 : HasDerivAt L v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t₀
    rw [one_smul] at h
    exact h
  have h_le_hyp_12380 : Tendsto L (𝓝 0) (𝓝 t₀) := by
    have := h_mem_hyp_2302.continuousAt.tendsto; rwa [h_le_hyp_4022] at this
  have h_step_hyp_15156 : AnalyticAt ℂ (χ ∘ L) 0 := by
    have := hχ t₀ ht₀; rw [← h_le_hyp_4022] at this; exact this.comp h_mem_hyp_2302
  have prop_fld_2202 : AnalyticAt ℂ (c ∘ L) 0 := by
    have := hc t₀ ht₀; rw [← h_le_hyp_4022] at this; exact this.comp h_mem_hyp_2302
  have h_eventually_hyp_92 : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.LinearRecurrenceNs4 ((χ ∘ L) ζ) ((c ∘ L) ζ) := by
    filter_upwards [h_le_hyp_12380 (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, h_le_hyp_790⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (c ∘ L) 0 h_step_hyp_15156 prop_fld_2202 h_eventually_hyp_92
  have h_step_hyp_61424 : (χ ∘ L) 0 = χ t₀ := by simp [h_le_hyp_4022]
  have h_step_hyp_19662 : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have h_step_hyp_23934 : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (h_step_hyp_23934.comp_hasDerivAt_of_eq 0 h_eq_hyp_5348 h_le_hyp_4022.symm).deriv
  rw [h_step_hyp_61424, h_step_hyp_19662] at h_le_hyp_790
  rw [← h_le_hyp_790]
  have hloc : (fun ζ => C.logDef_16 δ φ ((χ ∘ L) ζ) ((c ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [h_le_hyp_12380 heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, Pair.logDef_16] at hζ ⊢
    unfold complexAnalyticDef_94 at hζ
    linarith
  have h_ideal_mem_hyp_64 : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← h_le_hyp_4022] at this; exact this.comp h_mem_hyp_2302
  have h_le_hyp_8996 : (g ∘ L) 0 ≠ 0 := by simpa [h_le_hyp_4022] using (hfr t₀ ht₀).2
  have h_step_hyp_6334 : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (h_mem_hyp_2302.contDiffAt.restrict_scalars ℝ)
  have h_log_eq_hyp_6 : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (h_ideal_mem_hyp_64.contDiffAt.restrict_scalars ℝ)
  rw [complex_analytic_eq_lem_344 hloc, complex_analytic_eq_lem_514 _ h_step_hyp_6334 h_log_eq_hyp_6, log_norm_eq_zero_lem hL hG h_ideal_mem_hyp_64 h_le_hyp_8996, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (Space2 n) ψ' L 0 1 (by rw [h_le_hyp_4022]; exact hψ'.contDiffAt.of_le (by norm_num)) h_mem_hyp_2302
  rw [hchain, h_le_hyp_4022, h_eq_hyp_5348.hasFDerivAt.fderiv]
  simp

private lemma complex_analytic_prop_of_analytic_lem_12 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hE : CoreArithmeticNs144) (hF : IsContMatrixAbsExistsPred2)
    (hS : IsCompactEventuallyPred2) (h_step_hyp_44056 : IsComplexAnalyticEventuallyPred) {C : MatrixLinearClassesNs N n} {δ : ℝ} {U : Set (Space2 n)} {χ : Space2 n → Space2 N}
    {c : Space2 n → Fin n → Space2 C.R} {g : Space2 n → ℂ} {w : Space2 n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.IsFrame (χ t) (derivDef_128 χ t) ∧ C.LinearRecurrenceNs4 (χ t) (c t) ∧
      (∀ j, schemes_curves_prop_lem_8 C.field (χ t) (c t j) = fderiv ℂ χ t (convexMeasureDef_898 j)) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = complexAnalyticDef_94 C.toPair δ χ c g t + C.IsAbsExistsPred38 δ (χ t)) {t₀ : Space2 n} (ht₀ : t₀ ∈ U)
    {D κ : ℝ} (hD : ∀ φ, C.IsMatrixLinearMemPred60 δ φ → -D ≤ φ (χ t₀)) (hκ : 0 < κ)
    (hq : κ * (Real.exp D * matrixNormSumDef (χ t₀) ^ ((n + 1) * (C.k + 1))) ≤ matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ t₀) (c t₀)))
    {ψ : Space2 n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : IsMatrixDetNormLePred2 κ ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨h_eq_hyp_5362, hb₀, h_eq_hyp_3386, -⟩ := hfr t₀ ht₀
  have hbg : ∀ t ∈ U, C.LinearRecurrenceNs4 (χ t) (c t) ∧ g t ≠ 0 := fun t ht => ⟨(hfr t ht).2.1, (hfr t ht).2.2.2⟩
  set y := χ t₀ with hy
  set ψ' : Space2 n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have h_step_hyp_37204 : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : Space2 n → ℝ := fun s => ψ' s - complexAnalyticDef_94 C.toPair δ χ c g s with hΨ
  have h_eventually_hyp_60 : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact h_step_hyp_37204.contDiffAt.sub (complex_analytic_prop_of_analytic_lem_10 hG hχ hc hg hs (hbg s hs).1 (hbg s hs).2)
  obtain ⟨φ', h_step_hyp_35786, h_step_hyp_55940⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) h_eq_hyp_5362.2.2 h_eventually_hyp_60
  have h_step_hyp_19868 : Ψ t₀ = C.IsAbsExistsPred38 δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have h_step_hyp_61136 : φ' y = C.IsAbsExistsPred38 δ y := by rw [h_step_hyp_55940.self_of_nhds, h_step_hyp_19868]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (h_step_hyp_55940.and hmax)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ z in 𝓝[C.matrix_linear_nonempty_lem_12] y, ∀ η > 0, ∃ φ, C.IsMatrixLinearMemPred60 δ φ ∧ φ z < φ' z + η := by
    have coreArithmeticDef_1500 := ((hC N n C.toCone).2.2 y h_eq_hyp_5362.1).2.2.2.2 χ t₀ (hχ t₀ ht₀) rfl
      (by filter_upwards [hU.mem_nhds ht₀] with s hs using (hfr s hs).1) _ hW
    filter_upwards [coreArithmeticDef_1500, self_mem_nhdsWithin] with z hzs hz η hη
    obtain ⟨s, ⟨hsU, h_card_le_hyp_416, h_step_hyp_51892⟩, a, rfl⟩ := hzs
    have ha : a ≠ 0 := by rintro rfl; exact hz.1 (zero_smul _ _)
    obtain ⟨φ, hφ, h_step_hyp_1146⟩ := complex_analytic_exists_lem_102 hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, h_step_hyp_35786.2 a (χ s) ha, h_card_le_hyp_416]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at h_step_hyp_51892
    simp only [hΨ, hψ']
    linarith
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨h_step_hyp_44086, h_step_hyp_13916, h_step_hyp_30318⟩ := det_norm_eq_of_matrix_lem hG C.toPair (fderiv ℂ χ t₀) hb₀ h_eq_hyp_3386 M diff_det_eq_of_matrix_lem_6
  have hsup : C.IsExpSumExistsPred δ φ' y := by
    refine ⟨fun j => ∑ k, M j k • c t₀ k, h_step_hyp_44086, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + complexAnalyticDef_94 C.toPair δ χ c g s = ψ' s := by
        filter_upwards [h_step_hyp_55940] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.sum_eq_lem_32 δ φ' y (schemes_curves_prop_lem_8 C.field y (∑ k, M j k • c t₀ k)) = ∑ j, derivDef_60 ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [h_step_hyp_13916 j, complex_analytic_prop_of_analytic_lem hL hG hF hU hχ hc hg hbg h_step_hyp_35786 h_step_hyp_37204 ht₀ heq (M j)]
            exact tensor_liouville_eq_lem_874 ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · rw [h_step_hyp_30318, h_step_hyp_61136]
      have hP : 0 ≤ matrixNormSumDef y ^ ((n + 1) * (C.k + 1)) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have matrix_linear_eq_lem_5150 : Real.exp (-C.IsAbsExistsPred38 δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [complex_analytic_le_lem_6 hS hn hD])
      have h1 : Real.exp (-C.IsAbsExistsPred38 δ y) * matrixNormSumDef y ^ ((n + 1) * (C.k + 1)) ≤
          Real.exp D * matrixNormSumDef y ^ ((n + 1) * (C.k + 1)) :=
        mul_le_mul_of_nonneg_right matrix_linear_eq_lem_5150 hP
      have h2 : κ * (Real.exp D * matrixNormSumDef y ^ ((n + 1) * (C.k + 1))) <
          κ * (‖M.det‖ ^ 2 * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y (c t₀))) := by
        have hG₀ : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y (c t₀)) := ((hG C.P (n + 1)).1 _).2.1.2 hb₀.2
        have h3 := mul_lt_mul_of_pos_right hM hG₀
        rw [← mul_assoc]
        linarith
      linarith [lt_of_mul_lt_mul_left h2 hκ.le]
  obtain ⟨φ, hφ, h_step_hyp_1146⟩ := h_step_hyp_44056 N n C δ φ' y hn h_step_hyp_35786 hsup matrix_linear_eq_of_mvpoly_poly_lem_12
  have := complex_analytic_le_lem_58 hD hφ
  linarith

theorem deriv_ne_zero_lem_32 : IsCoreArithmeticEqPred362 := by
  intro hL hG hC hE hF hS h_step_hyp_44056 N n C δ U χ c g w hn hU hχ hc hg hw
  have hfr : ∀ t ∈ U, C.IsFrame (χ t) (derivDef_128 χ t) ∧ C.LinearRecurrenceNs4 (χ t) (c t) ∧
      (∀ j, schemes_curves_prop_lem_8 C.field (χ t) (c t j) = fderiv ℂ χ t (convexMeasureDef_898 j)) ∧ g t ≠ 0 :=
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1, (hw t ht).2.2.2.1⟩
  have hw' : ∀ t ∈ U, w t = complexAnalyticDef_94 C.toPair δ χ c g t + C.IsAbsExistsPred38 δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.2.2.1]; simp only [Pair.logDef_16, complexAnalyticDef_94]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (complexAnalyticDef_94 C.toPair δ χ c g) t := fun t ht =>
    (complex_analytic_prop_of_analytic_lem_10 hG hχ hc hg ht (hfr t ht).2.1 (hfr t ht).2.2.2).continuousAt
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.IsMatrixLinearMemPred60 δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 t ht
    obtain ⟨φ, hφ, h_step_hyp_1146⟩ := complex_analytic_exists_lem_102 hS hn (χ t) (sub_pos.2 ha)
    have h_ne_zero_hyp_686 : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds h_ne_zero_hyp_686)).comp (hχ t ht).continuousAt
    have hk : complexAnalyticDef_94 C.toPair δ χ c g t + φ (χ t) < a := by rw [hw' t ht] at h_step_hyp_1146; linarith
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hD] with s hs h_eq_hyp_5872
    simp only [Pi.add_apply] at hs
    rw [hw' s h_eq_hyp_5872.1]
    linarith [complex_analytic_le_lem_58 h_eq_hyp_5872.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 t ht
    refine ⟨complexAnalyticDef_94 C.toPair δ χ c g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (complexAnalyticDef_94 C.toPair δ χ c g t)))]
      with s h_eq_hyp_5872 hs
    rw [hw' s h_eq_hyp_5872.1]
    linarith [complex_analytic_le_lem_6 hS hn h_eq_hyp_5872.2]
  · intro t ht
    obtain ⟨D, hD⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 t ht
    have hG₀ : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ t) (c t)) := ((hG C.P (n + 1)).1 _).2.1.2 (hfr t ht).2.1.2
    have h_step_hyp_41780 : 0 < matrixNormSumDef (χ t) := tensor_liouville_lt_lem_26 (hfr t ht).1.1.1
    set κ := matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ t) (c t)) / (2 * (Real.exp D * matrixNormSumDef (χ t) ^ ((n + 1) * (C.k + 1)))) with h_step_hyp_31482
    have hκ : 0 < κ := by positivity
    have hqt : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ t) (c t)) - κ * (Real.exp D * matrixNormSumDef (χ t) ^ ((n + 1) * (C.k + 1))) := by
      have h_step_hyp_54572 : κ * (Real.exp D * matrixNormSumDef (χ t) ^ ((n + 1) * (C.k + 1))) = matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ t) (c t)) / 2 := by
        rw [h_step_hyp_31482]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (χ s) (c s)) -
        κ * (Real.exp D * matrixNormSumDef (χ s) ^ ((n + 1) * (C.k + 1)))) t :=
      (complex_analytic_eq_lem_470.continuous.continuousAt.comp (matrix_linear_eq_lem_5894 C.toPair (hχ t ht) (hc t ht)).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((cont_eq_lem_50.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, κ, hκ, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, h_eq_hyp_5872⟩, hsq⟩ := hball hs
    exact complex_analytic_prop_of_analytic_lem_12 hL hG hC hE hF hS h_step_hyp_44056 hn hU hχ hc hg hfr hw' hsU h_eq_hyp_5872 hκ
      (by simp at hsq; linarith) hψ hmax

end Arithmetic2.Hyperbolic.Log2
