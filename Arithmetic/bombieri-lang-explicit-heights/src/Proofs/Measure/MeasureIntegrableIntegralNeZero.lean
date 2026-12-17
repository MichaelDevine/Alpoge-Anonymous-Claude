import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26
import Proofs.MvPolynomial.MvpolyComplexEval6
import Proofs.Measure.MeasureMvpolyMatrixEq8
import Proofs.Measure.MeasureIntegrableIntegral9
import Proofs.Derivation.DerivationMvpolyMatrix9
import Proofs.Matrix.MatrixDetComplexEq15
import Proofs.Matrix.MatrixDetComplex37

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs11

open MeasureMvpolyNs26 MvpolyComplexNs5

variable {N R : ℕ}


private theorem aux_ne_zero_lem_310 {y : AuxStruct22 N} (hy : y ≠ 0) : aux_sym_1914 y ≠ 0 := by
  intro h
  apply hy
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using h'

private theorem aux_eq_lem_2454 (a : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (a • y) = ‖a‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_le_lem_319 (y : AuxStruct22 N) : ‖y‖ ^ 2 ≤ aux_sym_1914 y := by
  have h0 : 0 ≤ aux_sym_1914 y := Finset.sum_nonneg fun _ _ => by positivity
  have : ‖y‖ ≤ Real.sqrt (aux_sym_1914 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = aux_sym_1914 y := Real.sq_sqrt h0

private theorem eq_of_complex_lem_589 {a : ℂ} (ha : a ≠ 0) (y : AuxStruct22 N) (l : Fin N) : complexDef_585 (a • y) l = complexDef_585 y l := by
  funext k
  simp only [complexDef_585, Pi.smul_apply, smul_eq_mul, aux_eq_lem_2454, star_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rcases eq_or_ne (aux_sym_1914 y) 0 with h | h
  · simp [h]
  · have hn : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
    rw [hn]
    have ha' : star a ≠ 0 := star_ne_zero.2 ha
    field_simp

theorem norm_eq_of_mvpoly_complex_lem_3 {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (hσ : ∀ i l, (σ i l).IsHomogeneous e)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : AuxStruct22 N) :
    aux_sym_257 σ c (a • y) = ‖a‖ ^ (2 * e) / ‖a‖ ^ 2 * aux_sym_257 σ c y := by
  unfold aux_sym_257
  have aux_sym_6589 : ∀ l, (fun i => complexDef_585 (a • y) l ⬝ᵥ fun k => MvPolynomial.eval (a • y) (σ i k)) =
      (a ^ e) • fun i => complexDef_585 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k) := by
    intro l
    funext i
    rw [eq_of_complex_lem_589 ha]
    have : (fun k => MvPolynomial.eval (a • y) (σ i k)) = (a ^ e) • fun k => MvPolynomial.eval y (σ i k) := by
      funext k
      rw [DerivationMvpolyNs21.eval_lem (hσ i k)]
      rfl
    rw [this, dotProduct_smul]
    rfl
  simp only [aux_sym_6589, MatrixDetNs34.norm_eq_of_matrix_complex_lem_2, MeasureMvpolyNs25.eq_of_mvpoly_complex_lem_26 c ha, ← Finset.mul_sum, aux_eq_lem_2454, norm_pow]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [← pow_mul, mul_comm e 2]
  rcases eq_or_ne (aux_sym_1914 y) 0 with h | h
  · simp [h]
  · field_simp

private theorem of_mvpoly_complex_lem_43 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : AuxStruct22 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (aux_sym_257 σ c) y := by
  have h_step_36865 : ContDiffAt ℝ 2 (aux_sym_1914 : AuxStruct22 N → ℝ) y := MatrixDetNs9.aux_lem_2878.contDiffAt
  have h_step_13027 : ContDiffAt ℝ 2 (fun x : AuxStruct22 N => ((aux_sym_1914 x : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y h_step_36865
  have h_step_35368 : ContDiffAt ℝ 2 (fun x : AuxStruct22 N => (((aux_sym_1914 x)⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (h_step_36865.inv (aux_ne_zero_lem_310 hy))
  have h_step_40667 : ∀ k, ContDiffAt ℝ 2 (fun x : AuxStruct22 N => x k) y := fun k => (contDiff_apply ℝ ℂ k).contDiffAt
  have hconj : ∀ k, ContDiffAt ℝ 2 (fun x : AuxStruct22 N => star (x k)) y := fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp y (h_step_40667 k)
  have aux_sym_10077 : ∀ l k, ContDiffAt ℝ 2 (fun x : AuxStruct22 N => complexDef_585 x l k) y := by
    intro l k
    have : (fun x : AuxStruct22 N => complexDef_585 x l k) =
        fun x => (if l = k then 1 else 0) - x l * star (x k) * (((aux_sym_1914 x)⁻¹ : ℝ) : ℂ) := by
      funext x
      simp [complexDef_585, div_eq_mul_inv]
    rw [this]
    exact contDiffAt_const.sub (((h_step_40667 l).mul (hconj k)).mul h_step_35368)
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, ContDiffAt ℝ 2 (fun x : AuxStruct22 N => MvPolynomial.eval x p) y :=
    fun p => ((DerivationMvpolyNs21.aux_sym_3368 p y).contDiffAt).restrict_scalars ℝ
  have h_step_35614 : ContDiffAt ℝ 2 (fun x : AuxStruct22 N => fun i j => mvpolyMatrixComplexDef_7 c x i j) y :=
    ((MeasureMvpolyNs25.of_mvpoly_complex_lem_18 c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hsum : ContDiffAt ℝ 2 (fun x : AuxStruct22 N =>
      ∑ l, aux_sym_1413 (mvpolyMatrixComplexDef_7 c x) fun i => complexDef_585 x l ⬝ᵥ fun k => MvPolynomial.eval x (σ i k)) y := by
    refine ContDiffAt.sum fun l _ => ?_
    refine MatrixDetNs9.of_complex_lem_880 (G := fun x i j => mvpolyMatrixComplexDef_7 c x i j) h_step_35614 ?_
    refine contDiffAt_pi.2 fun i => ?_
    exact ContDiffAt.sum fun k _ => (aux_sym_10077 l k).mul (heval _)
  exact hsum.div h_step_36865 (aux_ne_zero_lem_310 hy)

private def mvpolyComplexNormDef_15 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (q : ℂ × AuxStruct22 N) : ℝ :=
  ‖q.1‖ ^ 2 * (aux_sym_1914 q.2 ^ β * aux_sym_257 σ c q.2)

private theorem of_mvpoly_complex_lem_83 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {q : ℂ × AuxStruct22 N} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (mvpolyComplexNormDef_15 σ c β) q := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℂ × AuxStruct22 N => ‖q.1‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × AuxStruct22 N => aux_sym_1914 q.2 ^ β) q :=
    (MatrixDetNs9.aux_lem_2878.contDiffAt.comp q contDiffAt_snd).pow β
  have h3 : ContDiffAt ℝ 2 (fun q : ℂ × AuxStruct22 N => aux_sym_257 σ c q.2) q :=
    (of_mvpoly_complex_lem_43 σ c hq).comp q contDiffAt_snd
  exact h1.mul (h2.mul h3)

private theorem norm_eq_of_mvpoly_complex_lem {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ) (y : AuxStruct22 N) :
    mvpolyComplexNormDef_15 σ c (b + 1) (w, a • y) = (‖a‖ ^ 2) ^ (b + e) * mvpolyComplexNormDef_15 σ c (b + 1) (w, y) := by
  simp only [mvpolyComplexNormDef_15, norm_eq_of_mvpoly_complex_lem_3 hσ c ha, aux_eq_lem_2454]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

private theorem complex_compact_eq_lem :
    IsCompact (closedBall (0 : ℂ) 1 ×ˢ {y : AuxStruct22 N | aux_sym_1914 y = 1}) := by
  refine (isCompact_closedBall 0 1).prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (MatrixDetNs9.aux_lem_2878 (n := 0)).continuous continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : AuxStruct22 N)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h := norm_le_lem_319 y
    rw [show aux_sym_1914 y = 1 from hy] at h
    nlinarith [norm_nonneg y]

private theorem complex_analytic_ne_zero_of_mvpoly_lem_3 (hL : matrixComplexAnalyticDef_2) {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ) :
    ∃ K ≥ 0, ∀ (X : ℂ → AuxStruct22 N) (z : ℂ), AnalyticAt ℂ X z → X z ≠ 0 → aux_sym_1914 (X z) ≤ 1 → ‖z‖ ≤ 1 →
      aux_sym_3547 (fun t => ‖t‖ ^ 2 * (aux_sym_1914 (X t) ^ (b + 1) * aux_sym_257 σ c (X t))) z 1 ≤
        K * (1 + aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) := by
  obtain ⟨K, hK0, hK⟩ := MeasureIntegrableNs50.norm_le_of_complex_compact_lem (f := mvpolyComplexNormDef_15 σ c (b + 1)) complex_compact_eq_lem
    fun q hq => of_mvpoly_complex_lem_83 σ c (b + 1) fun h0 => by
      have h1 : aux_sym_1914 q.2 = 1 := hq.2
      rw [h0] at h1
      simp [aux_sym_1914] at h1
  refine ⟨K, hK0, fun X z hX h_step_48588 hX1 hz => ?_⟩
  set ν := aux_sym_1914 (X z) with hν
  have h_step_12390 : 0 < ν := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (aux_ne_zero_lem_310 h_step_48588).symm
  have hq : 0 ≤ aux_sym_1914 (deriv X z) / ν := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) h_step_12390.le
  set a : ℂ := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) with ha
  have hnorm : ‖a‖ ^ 2 * ν = 1 := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h_step_12390.le, inv_mul_cancel₀ h_step_12390.ne']
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    simp at hnorm
  set Y : ℂ → ℂ × AuxStruct22 N := fun t => (t, a • X t) with hY
  have h_step_55675 : (fun t => ‖t‖ ^ 2 * (aux_sym_1914 (X t) ^ (b + 1) * aux_sym_257 σ c (X t))) =
      (fun x => ν ^ (b + e) * x) ∘ (mvpolyComplexNormDef_15 σ c (b + 1) ∘ Y) := by
    funext t
    simp only [Function.comp, hY, norm_eq_of_mvpoly_complex_lem hσ c b ha0]
    rw [show ν ^ (b + e) * ((‖a‖ ^ 2) ^ (b + e) * mvpolyComplexNormDef_15 σ c (b + 1) (t, X t)) =
        mvpolyComplexNormDef_15 σ c (b + 1) (t, X t) by rw [← mul_assoc, ← mul_pow, mul_comm ν, hnorm, one_pow, one_mul]]
    simp only [mvpolyComplexNormDef_15]
  have h_step_11579 : AnalyticAt ℂ Y z := analyticAt_id.prod ((analyticAt_const (v := a)).smul hX)
  have h_step_27161 : (Y z).2 ≠ 0 := smul_ne_zero ha0 h_step_48588
  have h_step_51685 : ContDiffAt ℝ 2 (mvpolyComplexNormDef_15 σ c (b + 1)) (Y z) := of_mvpoly_complex_lem_83 σ c (b + 1) h_step_27161
  have hcomp : ContDiffAt ℝ 2 (mvpolyComplexNormDef_15 σ c (b + 1) ∘ Y) z :=
    h_step_51685.comp z (h_step_11579.contDiffAt.restrict_scalars ℝ)
  have hχ : ContDiffAt ℝ 2 (fun x : ℝ => ν ^ (b + e) * x) ((mvpolyComplexNormDef_15 σ c (b + 1) ∘ Y) z) :=
    contDiffAt_const.mul contDiffAt_id
  rw [h_step_55675, hL.2.2.1 ℂ _ _ z 1 hcomp hχ, hL.2.1 ℂ (ℂ × AuxStruct22 N) _ Y z 1 h_step_51685 h_step_11579]
  have hd : deriv (fun x : ℝ => ν ^ (b + e) * x) = fun _ => ν ^ (b + e) := by
    funext x
    simp
  have hderiv : fderiv ℂ Y z 1 = (1, a • deriv X z) := by
    have h : HasDerivAt Y (1, a • deriv X z) z :=
      (hasDerivAt_id z).prodMk (hX.differentiableAt.hasDerivAt.const_smul a)
    rw [h.hasFDerivAt.fderiv]
    simp
  rw [hd, hderiv]
  simp only [deriv_const', zero_mul, add_zero]
  have hmem : Y z ∈ closedBall (0 : ℂ) 1 ×ˢ {y : AuxStruct22 N | aux_sym_1914 y = 1} := by
    refine ⟨by simpa using hz, ?_⟩
    show aux_sym_1914 (a • X z) = 1
    rw [aux_eq_lem_2454, hnorm]
  have h_step_21305 := (abs_le.1 (hK (Y z) hmem (1, a • deriv X z))).2
  have aux_sym_6589 : ‖((1 : ℂ), a • deriv X z)‖ ^ 2 ≤ 1 + aux_sym_1914 (deriv X z) / ν := by
    rw [Prod.norm_def]
    have h1 : ‖a • deriv X z‖ ^ 2 ≤ aux_sym_1914 (deriv X z) / ν := by
      refine (norm_le_lem_319 _).trans ?_
      have h2 : ‖a‖ ^ 2 * aux_sym_1914 (deriv X z) * ν = aux_sym_1914 (deriv X z) := by rw [mul_right_comm, hnorm, one_mul]
      rw [aux_eq_lem_2454, le_div_iff₀ h_step_12390, h2]
    rcases le_total ‖(1 : ℂ)‖ ‖a • deriv X z‖ with h | h
    · rw [max_eq_right h]
      linarith [hq]
    · rw [max_eq_left h]
      simp only [norm_one, one_pow]
      linarith [hq]
  have aux_sym_5406 : ν ^ (b + e) ≤ 1 := pow_le_one₀ h_step_12390.le hX1
  have h_step_46625 : 0 ≤ ν ^ (b + e) := by positivity
  have hR : 0 ≤ K * (1 + aux_sym_1914 (deriv X z) / ν) :=
    mul_nonneg hK0 (by linarith [hq])
  calc ν ^ (b + e) * aux_sym_3547 (mvpolyComplexNormDef_15 σ c (b + 1)) (Y z) (1, a • deriv X z)
      ≤ ν ^ (b + e) * (K * (1 + aux_sym_1914 (deriv X z) / ν)) :=
        mul_le_mul_of_nonneg_left (h_step_21305.trans (mul_le_mul_of_nonneg_left aux_sym_6589 hK0)) h_step_46625
    _ ≤ K * (1 + aux_sym_1914 (deriv X z) / ν) := by nlinarith

private theorem integrable_complex_lem_7 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => aux_sym_3547 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => aux_sym_3547 u x 1) z := by
    unfold aux_sym_3547
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_complex_ne_zero_of_mvpoly_lem (hL : matrixComplexAnalyticDef_2) {e : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {β : ℕ}
    (hβ : 1 ≤ β) : ∃ A, ∀ X : ℂ → AuxStruct22 N, AnalyticOnNhd ℂ X (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 ∧ aux_sym_1914 (X z) ≤ 1) →
        ∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => ‖t‖ ^ 2 * (aux_sym_1914 (X t) ^ β * aux_sym_257 σ c (X t))) z 1 ≤
          A * (1 + aux_sym_1195 X) := by
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := complex_analytic_ne_zero_of_mvpoly_lem_3 hL hσ c b
  refine ⟨K * ((volume (ball (0 : ℂ) 1)).toReal + 1), fun X hX h_step_54353 => ?_⟩
  have h_step_1989 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := (MatrixDetNs9.aux_lem_2878 (n := 0)).continuous
  have hfc : ContinuousOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z => aux_sym_1914 (deriv X z)) z := h_step_1989.continuousAt.comp (hX z hz).deriv.continuousAt
    have h2 : ContinuousAt (fun z => aux_sym_1914 (X z)) z := h_step_1989.continuousAt.comp (hX z hz).continuousAt
    exact (h1.div h2 (aux_ne_zero_lem_310 (h_step_54353 z hz).1)).continuousWithinAt
  have hfi : IntegrableOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (ball 0 1) :=
    (hfc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => ‖t‖ ^ 2 * (aux_sym_1914 (X t) ^ (b + 1) * aux_sym_257 σ c (X t))) z := fun z hz =>
    (of_mvpoly_complex_lem_83 σ c (b + 1) (h_step_54353 z hz).1).comp z
      ((analyticAt_id.prod (hX z hz)).contDiffAt.restrict_scalars ℝ)
  have h_step_36359 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
  have hE : 0 ≤ aux_sym_1195 X := setIntegral_nonneg measurableSet_ball fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hV : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  calc ∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => ‖t‖ ^ 2 * (aux_sym_1914 (X t) ^ (b + 1) * aux_sym_257 σ c (X t))) z 1
      ≤ ∫ z in ball (0 : ℂ) 1, K * (1 + aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) := by
        refine setIntegral_mono_on (integrable_complex_lem_7 hG) ((h_step_36359.add hfi).const_mul K) measurableSet_ball
          fun z hz => hK X z (hX z (ball_subset_closedBall hz)) (h_step_54353 z (ball_subset_closedBall hz)).1
            (h_step_54353 z (ball_subset_closedBall hz)).2 ?_
        simpa using (mem_ball_zero_iff.1 hz).le
    _ = K * ((volume (ball (0 : ℂ) 1)).toReal + aux_sym_1195 X) := by
        rw [integral_const_mul, integral_add h_step_36359 hfi]
        simp [aux_sym_1195, Measure.real]
    _ ≤ K * ((volume (ball (0 : ℂ) 1)).toReal + 1) * (1 + aux_sym_1195 X) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs11
