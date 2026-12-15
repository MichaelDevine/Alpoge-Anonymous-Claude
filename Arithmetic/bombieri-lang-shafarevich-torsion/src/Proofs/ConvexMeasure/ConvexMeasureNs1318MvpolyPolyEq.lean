import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs202ContEq56
import Proofs.ConvexMeasure.ConvexMeasureNs1372NormEq374

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1318

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.ConvexMeasureNs202

variable {N n : ℕ}

private lemma mvpoly_poly_eq_lem_864 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (a : ℂ)
    (y : Space2 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : ∑ i ∈ m.support, m i = d := (hp.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma norm_le_lem_182 (a : ℂ) (y : Space2 N) : matrixNormSumDef (a • y) = ‖a‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_eq_lem_30 {k : ℕ} (l : Fin k → ℂ) (B : Fin k → Space2 N) :
    matrixMatrixDef_4 (fun i => l i • B i) = (∏ i, ‖l i‖ ^ 2) * matrixMatrixDef_4 B := by
  have hM : (Matrix.of fun a b => star (l a • B a) ⬝ᵥ (l b • B b)) =
      Matrix.diagonal (fun a => star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b) * Matrix.diagonal l := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  unfold matrixMatrixDef_4
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h : (∏ a, star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det * ∏ a, l a =
      ((∏ i, ‖l i‖ ^ 2 : ℝ) : ℂ) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    rw [mul_comm _ (∏ a, l a), ← mul_assoc, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def]
    exact Complex.mul_conj' _
  rw [h, Complex.re_ofReal_mul]

theorem convex_measure_prop_lem_1586 {C : Pair N n} {T T' : ℝ} {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R}
    {L : ℂ → Fin (n + 1) → Space2 C.P} (h : C.IsMatrixLinearMemPred36 T X c L) (hT : T ≤ T') : C.IsMatrixLinearMemPred36 T' X c L :=
  ⟨h.1, convex_measure_exists_lem_132 h.2.1 hT, convex_measure_exists_lem_132 h.2.2.1 hT, convex_measure_exists_lem_132 h.2.2.2 hT⟩

theorem convex_measure_eq_lem_3384 {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {b : ℂ → ι → E} (hb : IsAnalyticDerivNormLePred T b) (i : ι) :
    IsAnalyticDerivNormLePred T (fun z => b z i) := by
  have matrix_linear_eq_lem_7622 : AnalyticOnNhd ℂ (fun z => b z i) (closedBall 0 1) := fun z hz => analyticAt_pi_iff.1 (hb.1 z hz) i
  refine ⟨matrix_linear_eq_lem_7622, fun z hz => (norm_le_pi_norm (b z) i).trans (hb.2.1 z hz), ?_⟩
  have matrix_linear_exists_lem_288 : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (fun z => b z i) w‖ ^ 2 ≤ ‖deriv b w‖ ^ 2 := fun w hw => by
    have hw' := ball_subset_closedBall hw
    have diff_deriv_eq_lem_12 : deriv (fun z => b z i) w = deriv b w i :=
      (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) i).symm
    rw [diff_deriv_eq_lem_12]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
  have hi1 : IntegrableOn (fun w => ‖deriv (fun z => b z i) w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((matrix_linear_eq_lem_7622.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have norm_le_lem_352 : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_mono_on hi1 norm_le_lem_352 measurableSet_ball matrix_linear_exists_lem_288).trans hb.2.2

theorem analytic_eq_of_mvpoly_poly_lem_16 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {s : Set ℂ}
    {X : ℂ → Space2 N} {w : ℂ → Space2 R} (hX : AnalyticOnNhd ℂ X s) (hw : AnalyticOnNhd ℂ w s) :
    AnalyticOnNhd ℂ (fun z => schemes_curves_prop_lem_8 σ (X z) (w z)) s := by
  intro z hz
  refine analyticAt_pi_iff.2 fun l => ?_
  simp only [schemes_curves_prop_lem_8]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := X) (z := z)
    (fun j => analyticAt_pi_iff.1 (hX z hz) j) (σ i l)
  exact (analyticAt_pi_iff.1 (hw z hz) i).mul (by simpa only [MvPolynomial.aeval_eq_eval] using hp)

theorem deriv_eq_of_diff_lem_70 {w : ℂ → Space2 N} (hw : DifferentiableAt ℂ w 0) :
    deriv (fun z => z • w z) 0 = w 0 := by
  have h : HasDerivAt (fun z => z • w z) ((0 : ℂ) • deriv w 0 + (1 : ℂ) • w 0) 0 :=
    (hasDerivAt_id' 0).smul hw.hasDerivAt
  rw [h.deriv, zero_smul, one_smul, zero_add]

theorem convex_measure_prop_lem_1084 {C : Pair N n} {x : Space2 N} {v : ℝ} (h : C.MatrixLinearNs1594 x v) {a : ℂ} (ha : a ≠ 0) :
    C.MatrixLinearNs1594 (a • x) v := by
  intro c
  obtain ⟨hf, core_arithmetic_eq_lem_15176, h_submodule_mem_hyp_8⟩ := C.degrees
  set d : Fin n → Space2 C.R := fun j => a ^ C.e • c j with hd
  have matrixLinearDef_1242 : ∀ {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) (w : Space2 R) (t : ℂ),
      schemes_curves_prop_lem_8 σ y (t • w) = t • schemes_curves_prop_lem_8 σ y w := by
    intro R P σ y w t
    funext l
    simp only [schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_step_hyp_18522 : ∀ w : Space2 C.R, schemes_curves_prop_lem_8 C.field (a • x) w = a ^ C.e • schemes_curves_prop_lem_8 C.field x w := by
    intro w
    funext l
    simp only [schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mvpoly_poly_eq_lem_864 (hf i l)]
    ring
  have zmodDef_48 : ∀ w : Space2 C.R, schemes_curves_prop_lem_8 C.value (a • x) w = a ^ (C.e + C.k) • schemes_curves_prop_lem_8 C.value x w := by
    intro w
    funext l
    simp only [schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mvpoly_poly_eq_lem_864 (core_arithmetic_eq_lem_15176 i l)]
    ring
  have hV : C.mvpolyPolyCoeffDef (a • x) c =
      fun i => (Fin.cons (a ^ (C.k + 1)) (fun _ => a ^ C.k) : Fin (n + 1) → ℂ) i • C.mvpolyPolyCoeffDef x d i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact mvpoly_poly_eq_lem_864 (h_submodule_mem_hyp_8 l) a x
    · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ, zmodDef_48, hd, matrixLinearDef_1242, smul_smul, pow_add]
      ring_nf
  have hF : (Fin.cons (a • x) (fun j => schemes_curves_prop_lem_8 C.field (a • x) (c j)) : Fin (n + 1) → Space2 N) =
      fun i => (Fin.cons a (fun _ => 1) : Fin (n + 1) → ℂ) i •
        (Fin.cons x (fun j => schemes_curves_prop_lem_8 C.field x (d j)) : Fin (n + 1) → Space2 N) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [h_step_hyp_18522, hd, matrixLinearDef_1242]
  rw [hV, norm_eq_lem_30, hF, norm_eq_lem_30, norm_le_lem_182]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, mul_one]
  have h1 := h d
  have hP : 0 ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n := by positivity
  calc (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x d)
      ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * (Real.exp v * matrixNormSumDef x ^ ((n + 1) * C.k) *
          matrixMatrixDef_4 (Fin.cons x fun j => schemes_curves_prop_lem_8 C.field x (d j) : Fin (n + 1) → Space2 N)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = _ := by ring

private lemma cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma norm_eq_of_matrix_lem_16 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : Space2 k) :
    convexMeasureDef_116 H (c • V) = ‖c‖ ^ 2 * convexMeasureDef_116 H V := by
  unfold convexMeasureDef_116
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma matrix_eq_of_cont_lem_2 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × Space2 k => convexMeasureDef_116 (Matrix.of p.1) p.2 := by
  unfold convexMeasureDef_116
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

private lemma matrix_eq_lem_2834 (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (y V : Space2 N) :
    C.sum_eq_lem_32 δ φ y V - C.sum_eq_lem_32 0 φ y V = δ * (convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V + matrixNormDef y V) := by
  unfold MatrixLinearClassesNs.sum_eq_lem_32
  ring

private lemma cont_eq_lem_350 (formHeight : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) (δ : ℝ) {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    ContinuousOn (fun z => C.sum_eq_lem_32 δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_ne_zero_hyp_124, h_matrix_mem_hyp_2⟩ := (formHeight N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_ne_zero_hyp_124.comp hX.continuousOn hXC
  refine (matrix_eq_of_cont_lem_2.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_matrix_mem_hyp_2 (X z) (hXC z hz)).2 (deriv X z))

private lemma integrable_deriv_eq_of_analytic_lem_12 (formHeight : IsContMatrixAbsExistsPred2) (h_step_hyp_45564 : IsLogNormIntegralMemPred) (C : MatrixLinearClassesNs N n) (δ : ℝ)
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.sum_eq_lem_32 δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := cont_eq_lem_350 formHeight C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (ConvexMeasureNs1372.integrable_log_norm_eq_lem_4 h_step_hyp_45564).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem deriv_exists_of_analytic_lem (formHeight : IsContMatrixAbsExistsPred2) (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (h_step_hyp_16184 : IsSumIffPred8) (C : MatrixLinearClassesNs N n)
    {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {Y : ℂ → Space2 N} {e : ℂ → ℂ}
    (hY : AnalyticOnNhd ℂ Y (closedBall 0 1)) (he : AnalyticOnNhd ℂ e (closedBall 0 1))
    (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0) (h_le_hyp_4622 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.matrix_linear_nonempty_lem_12)
    (h_le_hyp_6506 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.tot_deg_ne_zero_lem_2) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.MatrixLinearNs106 x (fun z => e z • Y z)) ∧
    C.derivLogNormDef δ φ (fun z => e z • Y z) = C.derivLogNormDef δ φ Y ∧
    matrixNormDef (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = matrixNormDef (Y 0) (deriv Y 0) := by
  have IsConvexMeasureExistsPred82 : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz =>
    (((h_step_hyp_47220 N n C.toCone).2.2 (Y z) (h_le_hyp_4622 z hz)).1 (e z) (he0 z hz)).1
  have h_step_hyp_14122 : ∀ z ∈ ball (0 : ℂ) 1, e z • Y z ∈ C.tot_deg_ne_zero_lem_2 := fun z hz =>
    ((h_step_hyp_16184 N n C.toPair (Y z) (h_le_hyp_4622 z (ball_subset_closedBall hz))).2.2.1 (h_le_hyp_6506 z hz)).1 (e z)
      (he0 z (ball_subset_closedBall hz))
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (IsConvexMeasureExistsPred82 z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      h_step_hyp_14122⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => matrixNormSumDef (deriv (fun z => e z • Y z) z) / matrixNormSumDef (e z • Y z)) (closedBall 0 1) :=
      (cont_eq_lem_56.comp_continuousOn IsConvexMeasureExistsPred82.deriv.continuousOn).div
        (cont_eq_lem_56.comp_continuousOn IsConvexMeasureExistsPred82.continuousOn) fun z hz => (tensor_liouville_lt_lem_26 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (formHeight N n C δ φ hφ).2.1
    unfold MatrixLinearClassesNs.derivLogNormDef
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (h_le_hyp_4622 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((h_eq_hyp_4872 N 0).2 (Y 0) (h_le_hyp_4622 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

theorem sum_le_of_analytic_lem (formHeight : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N} {b : ℂ → Fin n → Space2 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.sum_eq_lem_32 δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_ne_zero_hyp_124, hH⟩ := (formHeight N n C δ φ hφ).1
  have h_step_hyp_52550 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.sum_eq_lem_32 δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_card_eq_hyp_30 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_cont_hyp_184 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_ne_zero_hyp_124.comp h_card_eq_hyp_30 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (matrix_eq_of_cont_lem_2 (k := N)).comp_continuousOn (h_cont_hyp_184.prodMk hV)
    refine (hQ.mono h_step_hyp_52550).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_step_hyp_52550 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.sum_eq_lem_32 δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have matrix_linear_eq_lem_13028 : ‖z‖ = 1 := by simpa using hz
    have h_eq_hyp_8498 := hXC z (h_step_hyp_52550 hz)
    calc ∑ j, C.sum_eq_lem_32 δ φ (X z) (z • b z j) = ∑ j, C.sum_eq_lem_32 δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_eq_hyp_8498).2, (hH (X z) h_eq_hyp_8498).2, norm_eq_of_matrix_lem_16, matrix_linear_eq_lem_13028, one_pow, one_mul]
      _ ≤ n := hs z hz

theorem convex_measure_le_of_analytic_lem (formHeight : IsContMatrixAbsExistsPred2) (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_45564 : IsLogNormIntegralMemPred) (C : MatrixLinearClassesNs N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    C.derivLogNormDef 0 φ X ≤ C.derivLogNormDef δ φ X := by
  unfold MatrixLinearClassesNs.derivLogNormDef
  refine setIntegral_mono_on (integrable_deriv_eq_of_analytic_lem_12 formHeight h_step_hyp_45564 C 0 hφ hX hXC)
    (integrable_deriv_eq_of_analytic_lem_12 formHeight h_step_hyp_45564 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have diff_on_diff_exists_lem_8 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.artin_galois_prop_lem_800.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ matrixNormDef (X z) (deriv X z) := (((h_eq_hyp_4872 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := matrix_eq_lem_2834 C δ φ (X z) (deriv X z)
  have h2 : C.sum_eq_lem_32 0 φ (X z) (deriv X z) ≤ C.sum_eq_lem_32 δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem log_prop_of_analytic_exp_lem (formHeight : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ)
    {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.LinearRecurrenceNs4 (X z) (c z))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1 ∧ Real.exp (-φ (X z)) ≤ matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X z) (c z))) :
    -Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X 0) (c 0))) + (n + 1) * (C.k + 1) * Real.log (matrixNormSumDef (X 0)) ≤
      φ (X 0) + C.derivLogNormDef 0 φ X := by
  have hchar := (formHeight N n C 0 φ hφ).2.2.2 X c hX hc hB
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ C.logDef_16 0 φ (X z) (c z) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X z) (c z)) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X z) (c z))) := (Real.le_log_iff_exp_le hg).2 h2
    simp only [Pair.logDef_16, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [Pair.logDef_16, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1318
