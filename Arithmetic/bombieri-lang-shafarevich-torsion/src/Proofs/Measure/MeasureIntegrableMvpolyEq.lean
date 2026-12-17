import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureIntegrableMvpoly
import Proofs.Measure.MeasureIntegrableMatrixEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureIntegrableNs27

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.MeasureIntegrableNs7

variable {N n : ℕ}

private lemma eval_eq_lem_43 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (a : ℂ)
    (y : AuxStruct22 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : ∑ i ∈ m.support, m i = d := (hp.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma aux_eq_lem_2454 (a : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (a • y) = ‖a‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_eq_of_complex_lem_3 {k : ℕ} (l : Fin k → ℂ) (B : Fin k → AuxStruct22 N) :
    aux_decl_156 (fun i => l i • B i) = (∏ i, ‖l i‖ ^ 2) * aux_decl_156 B := by
  have hM : (Matrix.of fun a b => star (l a • B a) ⬝ᵥ (l b • B b)) =
      Matrix.diagonal (fun a => star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b) * Matrix.diagonal l := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  unfold aux_decl_156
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

theorem of_complex_lem_826 {C : Pair N n} {T T' : ℝ} {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (h : C.complexDistDef_11 T X c L) (hT : T ≤ T') : C.complexDistDef_11 T' X c L :=
  ⟨h.1, of_complex_norm_lem_11 h.2.1 hT, of_complex_norm_lem_11 h.2.2.1 hT, of_complex_norm_lem_11 h.2.2.2 hT⟩

theorem of_complex_norm_lem_22 {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {b : ℂ → ι → E} (hb : integralComplexDerivDef_12 T b) (i : ι) :
    integralComplexDerivDef_12 T (fun z => b z i) := by
  have aux_sym_6026 : AnalyticOnNhd ℂ (fun z => b z i) (closedBall 0 1) := fun z hz => analyticAt_pi_iff.1 (hb.1 z hz) i
  refine ⟨aux_sym_6026, fun z hz => (norm_le_pi_norm (b z) i).trans (hb.2.1 z hz), ?_⟩
  have aux_sym_2202 : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (fun z => b z i) w‖ ^ 2 ≤ ‖deriv b w‖ ^ 2 := fun w hw => by
    have hw' := ball_subset_closedBall hw
    have aux_sym_2511 : deriv (fun z => b z i) w = deriv b w i :=
      (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) i).symm
    rw [aux_sym_2511]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
  have hi1 : IntegrableOn (fun w => ‖deriv (fun z => b z i) w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((aux_sym_6026.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have aux_sym_3241 : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_mono_on hi1 aux_sym_3241 measurableSet_ball aux_sym_2202).trans hb.2.2

theorem complex_of_mvpoly_lem_7 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {s : Set ℂ}
    {X : ℂ → AuxStruct22 N} {w : ℂ → AuxStruct22 R} (hX : AnalyticOnNhd ℂ X s) (hw : AnalyticOnNhd ℂ w s) :
    AnalyticOnNhd ℂ (fun z => aux_decl_119 σ (X z) (w z)) s := by
  intro z hz
  refine analyticAt_pi_iff.2 fun l => ?_
  simp only [aux_decl_119]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := X) (z := z)
    (fun j => analyticAt_pi_iff.1 (hX z hz) j) (σ i l)
  exact (analyticAt_pi_iff.1 (hw z hz) i).mul (by simpa only [MvPolynomial.aeval_eq_eval] using hp)

theorem deriv_eq_of_complex_lem_21 {w : ℂ → AuxStruct22 N} (hw : DifferentiableAt ℂ w 0) :
    deriv (fun z => z • w z) 0 = w 0 := by
  have h : HasDerivAt (fun z => z • w z) ((0 : ℂ) • deriv w 0 + (1 : ℂ) • w 0) 0 :=
    (hasDerivAt_id' 0).smul hw.hasDerivAt
  rw [h.deriv, zero_smul, one_smul, zero_add]

theorem of_complex_lem_565 {C : Pair N n} {x : AuxStruct22 N} {v : ℝ} (h : C.AuxNs3938 x v) {a : ℂ} (ha : a ≠ 0) :
    C.AuxNs3938 (a • x) v := by
  intro c
  obtain ⟨hf, aux_sym_6589, h_step_8547⟩ := C.degrees
  set d : Fin n → AuxStruct22 C.R := fun j => a ^ C.e • c j with hd
  have aux_sym_8385 : ∀ {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) (w : AuxStruct22 R) (t : ℂ),
      aux_decl_119 σ y (t • w) = t • aux_decl_119 σ y w := by
    intro R P σ y w t
    funext l
    simp only [aux_decl_119, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_step_16375 : ∀ w : AuxStruct22 C.R, aux_decl_119 C.field (a • x) w = a ^ C.e • aux_decl_119 C.field x w := by
    intro w
    funext l
    simp only [aux_decl_119, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_eq_lem_43 (hf i l)]
    ring
  have aux_sym_1515 : ∀ w : AuxStruct22 C.R, aux_decl_119 C.value (a • x) w = a ^ (C.e + C.k) • aux_decl_119 C.value x w := by
    intro w
    funext l
    simp only [aux_decl_119, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_eq_lem_43 (aux_sym_6589 i l)]
    ring
  have hV : C.aux_sym_77 (a • x) c =
      fun i => (Fin.cons (a ^ (C.k + 1)) (fun _ => a ^ C.k) : Fin (n + 1) → ℂ) i • C.aux_sym_77 x d i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp only [Pair.aux_sym_77, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact eval_eq_lem_43 (h_step_8547 l) a x
    · simp only [Pair.aux_sym_77, Fin.cons_succ, aux_sym_1515, hd, aux_sym_8385, smul_smul, pow_add]
      ring_nf
  have hF : (Fin.cons (a • x) (fun j => aux_decl_119 C.field (a • x) (c j)) : Fin (n + 1) → AuxStruct22 N) =
      fun i => (Fin.cons a (fun _ => 1) : Fin (n + 1) → ℂ) i •
        (Fin.cons x (fun j => aux_decl_119 C.field x (d j)) : Fin (n + 1) → AuxStruct22 N) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [h_step_16375, hd, aux_sym_8385]
  rw [hV, norm_eq_of_complex_lem_3, hF, norm_eq_of_complex_lem_3, aux_eq_lem_2454]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, mul_one]
  have h1 := h d
  have hP : 0 ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n := by positivity
  calc (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * aux_decl_156 (C.aux_sym_77 x d)
      ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * (Real.exp v * aux_sym_1914 x ^ ((n + 1) * C.k) *
          aux_decl_156 (Fin.cons x fun j => aux_decl_119 C.field x (d j) : Fin (n + 1) → AuxStruct22 N)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = _ := by ring

private lemma continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma norm_eq_of_matrix_complex_lem_2 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : AuxStruct22 k) :
    aux_sym_1413 H (c • V) = ‖c‖ ^ 2 * aux_sym_1413 H V := by
  unfold aux_sym_1413
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma matrix_complex_lem_21 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × AuxStruct22 k => aux_sym_1413 (Matrix.of p.1) p.2 := by
  unfold aux_sym_1413
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

private lemma matrix_eq_lem_324 (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (y V : AuxStruct22 N) :
    C.aux_sym_198 δ φ y V - C.aux_sym_198 0 φ y V = δ * (aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V + aux_decl_566 y V) := by
  unfold aux_sym_1527.aux_sym_198
  ring

private lemma continuous_lem_203 (aux_sym_9179 : aux_decl_748) (C : aux_sym_1527 N n) (δ : ℝ) {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    ContinuousOn (fun z => C.aux_sym_198 δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_step_3871, h_step_26561⟩ := (aux_sym_9179 N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_step_3871.comp hX.continuousOn hXC
  refine (matrix_complex_lem_21.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_step_26561 (X z) (hXC z hz)).2 (deriv X z))

private lemma integrable_deriv_of_complex_lem_10 (aux_sym_9179 : aux_decl_748) (h_step_40221 : integralComplexDistDef) (C : aux_sym_1527 N n) (δ : ℝ)
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.aux_sym_198 δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := continuous_lem_203 aux_sym_9179 C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (MeasureIntegrableNs31.integrable_complex_lem_9 h_step_40221).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem complex_deriv_eq_of_dist_lem (aux_sym_9179 : aux_decl_748) (h_step_28269 : sum_aux_7) (h_step_41740 : complexDef_582) (h_step_14264 : auxDef_3803) (C : aux_sym_1527 N n)
    {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {Y : ℂ → AuxStruct22 N} {e : ℂ → ℂ}
    (hY : AnalyticOnNhd ℂ Y (closedBall 0 1)) (he : AnalyticOnNhd ℂ e (closedBall 0 1))
    (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0) (h_step_16762 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.aux_sym_8060)
    (h_step_23325 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.aux_decl_300) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.AuxNs331 x (fun z => e z • Y z)) ∧
    C.integralComplexDerivDef_2 δ φ (fun z => e z • Y z) = C.integralComplexDerivDef_2 δ φ Y ∧
    aux_decl_566 (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = aux_decl_566 (Y 0) (deriv Y 0) := by
  have aux_sym_5944 : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.aux_sym_8060 := fun z hz =>
    (((h_step_41740 N n C.toCone).2.2 (Y z) (h_step_16762 z hz)).1 (e z) (he0 z hz)).1
  have h_step_12450 : ∀ z ∈ ball (0 : ℂ) 1, e z • Y z ∈ C.aux_decl_300 := fun z hz =>
    ((h_step_14264 N n C.toPair (Y z) (h_step_16762 z (ball_subset_closedBall hz))).2.2.1 (h_step_23325 z hz)).1 (e z)
      (he0 z (ball_subset_closedBall hz))
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (aux_sym_5944 z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      h_step_12450⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => aux_sym_1914 (deriv (fun z => e z • Y z) z) / aux_sym_1914 (e z • Y z)) (closedBall 0 1) :=
      (continuous_lem_26.comp_continuousOn aux_sym_5944.deriv.continuousOn).div
        (continuous_lem_26.comp_continuousOn aux_sym_5944.continuousOn) fun z hz => (aux_lt_lem_788 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (aux_sym_9179 N n C δ φ hφ).2.1
    unfold aux_sym_1527.integralComplexDerivDef_2
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (h_step_16762 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((h_step_28269 N 0).2 (Y 0) (h_step_16762 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

theorem sum_le_of_complex_dist_lem (aux_sym_9179 : aux_decl_748) (C : aux_sym_1527 N n) {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N} {b : ℂ → Fin n → AuxStruct22 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.aux_sym_198 δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.aux_sym_198 δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_step_3871, hH⟩ := (aux_sym_9179 N n C δ φ hφ).1
  have h_step_46513 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.aux_sym_198 δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_step_18364 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_step_37984 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_step_3871.comp h_step_18364 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (matrix_complex_lem_21 (k := N)).comp_continuousOn (h_step_37984.prodMk hV)
    refine (hQ.mono h_step_46513).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_step_46513 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.aux_sym_198 δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have aux_sym_10234 : ‖z‖ = 1 := by simpa using hz
    have h_step_48588 := hXC z (h_step_46513 hz)
    calc ∑ j, C.aux_sym_198 δ φ (X z) (z • b z j) = ∑ j, C.aux_sym_198 δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_step_48588).2, (hH (X z) h_step_48588).2, norm_eq_of_matrix_complex_lem_2, aux_sym_10234, one_pow, one_mul]
      _ ≤ n := hs z hz

theorem le_of_complex_dist_lem_6 (aux_sym_9179 : aux_decl_748) (h_step_28269 : sum_aux_7) (h_step_40221 : integralComplexDistDef) (C : aux_sym_1527 N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    C.integralComplexDerivDef_2 0 φ X ≤ C.integralComplexDerivDef_2 δ φ X := by
  unfold aux_sym_1527.integralComplexDerivDef_2
  refine setIntegral_mono_on (integrable_deriv_of_complex_lem_10 aux_sym_9179 h_step_40221 C 0 hφ hX hXC)
    (integrable_deriv_of_complex_lem_10 aux_sym_9179 h_step_40221 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have aux_sym_5417 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ aux_sym_1413 (Matrix.of (C.aux_sym_3533 (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.aux_sym_2840.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ aux_decl_566 (X z) (deriv X z) := (((h_step_28269 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := matrix_eq_lem_324 C δ φ (X z) (deriv X z)
  have h2 : C.aux_sym_198 0 φ (X z) (deriv X z) ≤ C.aux_sym_198 δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem log_le_of_complex_dist_lem (aux_sym_9179 : aux_decl_748) (C : aux_sym_1527 N n) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ)
    {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (X z) (c z))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1 ∧ Real.exp (-φ (X z)) ≤ aux_decl_156 (C.aux_sym_77 (X z) (c z))) :
    -Real.log (aux_decl_156 (C.aux_sym_77 (X 0) (c 0))) + (n + 1) * (C.k + 1) * Real.log (aux_sym_1914 (X 0)) ≤
      φ (X 0) + C.integralComplexDerivDef_2 0 φ X := by
  have hchar := (aux_sym_9179 N n C 0 φ hφ).2.2.2 X c hX hc hB
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ C.aux_sym_1459 0 φ (X z) (c z) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < aux_decl_156 (C.aux_sym_77 (X z) (c z)) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (aux_decl_156 (C.aux_sym_77 (X z) (c z))) := (Real.le_log_iff_exp_le hg).2 h2
    simp only [Pair.aux_sym_1459, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [Pair.aux_sym_1459, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureIntegrableNs27
