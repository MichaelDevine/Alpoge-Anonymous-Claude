import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26
import Proofs.MvPolynomial.MvpolyComplexEval6
import Proofs.Measure.MeasureIntegrableIntegral22
import Proofs.Measure.MeasureIntegralComplex3
import Proofs.Measure.MeasureComplexFilterLe
import Proofs.Measure.MeasureIntegrableIntegral9
import Proofs.Measure.MeasureIntegrableIntegralEq17

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs1796

open MeasureMvpolyNs26 MvpolyComplexNs5

variable {N n R : ℕ}

private theorem eval_of_mvpoly_lem_13 {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ContDiff ℝ ∞ fun w : ι → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

private theorem aux_lem_2878 : ContDiff ℝ ∞ (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  have : (aux_sym_1914 : AuxStruct22 N → ℝ) = fun v => ∑ i, ‖v i‖ ^ 2 := rfl
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem aux_eq_zero_lem_591 {y : AuxStruct22 N} (h : aux_sym_1914 y = 0) : y = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖y i‖).1 h
  funext i
  simpa using this i (Finset.mem_univ i)

private theorem aux_lem_7265 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (fun x => star (f x)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

private theorem aux_le_lem_9461 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem of_mvpoly_complex_lem_57 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : AuxStruct22 N} (hy : y ≠ 0)
    (i k : Fin R) : ContDiffAt ℝ ∞ (fun y : AuxStruct22 N => mvpolyMatrixComplexDef_7 c y i k) y := by
  have hn : aux_sym_1914 y ≠ 0 := fun h => hy (aux_eq_zero_lem_591 h)
  have aux_sym_7472 : ContDiffAt ℝ ∞ (fun y : AuxStruct22 N => fun q : Fin N × Fin N => y q.1 * star (y q.2) / (aux_sym_1914 y : ℂ)) y := by
    rw [contDiffAt_pi]
    intro q
    have h1 : ContDiffAt ℝ ∞ (fun y : AuxStruct22 N => y q.1 * star (y q.2)) y :=
      (contDiff_apply ℝ ℂ q.1).contDiffAt.mul (aux_lem_7265 (contDiff_apply ℝ ℂ q.2).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun y : AuxStruct22 N => (((aux_sym_1914 y)⁻¹ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (aux_lem_2878.contDiffAt.inv hn)
    have h3 : (fun y : AuxStruct22 N => y q.1 * star (y q.2) / (aux_sym_1914 y : ℂ)) =
        fun y : AuxStruct22 N => y q.1 * star (y q.2) * (((aux_sym_1914 y)⁻¹ : ℝ) : ℂ) := by
      funext y
      simp [div_eq_mul_inv]
    rw [h3]
    exact h1.mul h2
  exact (eval_of_mvpoly_lem_13 (c i k)).contDiffAt.comp y aux_sym_7472

private def mvpolyMatrixComplexDef_12 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) (ℓ : Fin (n + 1) → AuxStruct22 N) :
    Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => ℓ a.succ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)

private def mvpolyTraceComplexDef (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) : ℝ :=
  aux_sym_1914 p.1 ^ β * ((mvpolyMatrixComplexDef_12 σ p.1 p.2).conjTranspose * mvpolyMatrixComplexDef_7 c p.1 * mvpolyMatrixComplexDef_12 σ p.1 p.2).trace.re

private theorem of_mvpoly_complex_lem_70 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)}
    (hp : p.1 ≠ 0) : ContDiffAt ℝ 2 (mvpolyTraceComplexDef σ c β) p := by
  have hS : ∀ i a, ContDiffAt ℝ 2 (fun p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => mvpolyMatrixComplexDef_12 σ p.1 p.2 i a) p := by
    intro i a
    simp only [mvpolyMatrixComplexDef_12, Matrix.of_apply, dotProduct]
    exact ContDiffAt.sum fun l _ =>
      (((contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ (AuxStruct22 N) a.succ).comp contDiff_snd)).mul
        ((eval_of_mvpoly_lem_13 (σ i l)).comp contDiff_fst)).contDiffAt.of_le aux_le_lem_9461
  have hC : ∀ i k, ContDiffAt ℝ 2 (fun p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => mvpolyMatrixComplexDef_7 c p.1 i k) p :=
    fun i k => ((of_mvpoly_complex_lem_57 c hp i k).comp p contDiffAt_fst).of_le aux_le_lem_9461
  have aux_sym_6778 : ContDiffAt ℝ 2 (fun p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) =>
      ((mvpolyMatrixComplexDef_12 σ p.1 p.2).conjTranspose * mvpolyMatrixComplexDef_7 c p.1 * mvpolyMatrixComplexDef_12 σ p.1 p.2).trace) p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (aux_lem_7265 (hS i a)).mul (hC i k)).mul (hS k a)
  exact ((aux_lem_2878.comp contDiff_fst).contDiffAt.of_le aux_le_lem_9461).pow β |>.mul
    (Complex.reCLM.contDiff.contDiffAt.comp p aux_sym_6778)

private theorem integrable_deriv_of_complex_lem_7 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    fun z hz => ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt).mono_set ball_subset_closedBall

private theorem sum_le_lem_103 (y : Fin n → Fin n → ℝ) :
    (∑ a, ∑ j, y a j) ^ 2 ≤ (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by
  calc (∑ a, ∑ j, y a j) ^ 2 ≤ n * ∑ a, (∑ j, y a j) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ∑ j, y a j)
    _ ≤ n * ∑ a, (n * ∑ j, y a j ^ 2) := by
        gcongr with a
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => y a j)
    _ = (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by rw [← Finset.mul_sum]; ring

theorem matrix_complex_le_of_mvpoly_lem (hL : matrixComplexAnalyticDef_2) (hG : integralComplexDistDef) {C : Cone N n}
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (β : ℕ) (T : ℝ) : ∃ T', ∀ (X : ℂ → AuxStruct22 N) (B : ℂ → Fin n → AuxStruct22 N) (L : ℂ → Fin (n + 1) → AuxStruct22 N)
      (U : ℂ → Fin n → Fin n → ℂ), C.auxDef_5547 T X B L → (∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) →
      AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ sphere (0 : ℂ) 1,
        (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyComplexDef_12 σ c L X z)) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
        aux_sym_1914 (X z) ^ β * aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 σ c L X z)) w ≤ aux_sym_1914 ((Matrix.of (U z)).mulVec w)) →
      integralComplexDerivDef_12 T' (aux_sym_5633 U B) := by
  classical
  set K : Set (AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N)) :=
    {p | ‖p.1‖ ≤ T ∧ ‖p.2‖ ≤ T ∧ 1 ≤ ((N : ℝ) * T) ^ 2 * aux_sym_1914 p.1}
  have hK0 : ∀ p ∈ K, p.1 ≠ 0 := by
    rintro p ⟨-, -, h⟩ h0
    rw [h0] at h
    simp [aux_sym_1914] at h
    linarith
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : Continuous fun p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => ‖p.1‖ := continuous_norm.comp continuous_fst
      have h2 : Continuous fun p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => ‖p.2‖ := continuous_norm.comp continuous_snd
      have h3 : Continuous fun p : AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) => ((N : ℝ) * T) ^ 2 * aux_sym_1914 p.1 :=
        continuous_const.mul (aux_lem_2878.continuous.comp continuous_fst)
      exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        (isClosed_le continuous_const h3))
    · refine isBounded_iff_forall_norm_le.2 ⟨T, fun p hp => ?_⟩
      rw [Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have aux_sym_4595 : ∀ p ∈ K, ContDiffAt ℝ 2 (mvpolyTraceComplexDef σ c β) p := fun p hp => of_mvpoly_complex_lem_70 σ c β (hK0 p hp)
  obtain ⟨M₀, h_step_7816⟩ := hKc.exists_bound_of_continuousOn (f := mvpolyTraceComplexDef σ c β)
    fun p hp => (aux_sym_4595 p hp).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀, h_step_37913⟩ := MeasureIntegrableNs50.integral_complex_le_of_compact_lem hL hKc aux_sym_4595
  set M := Real.sqrt (max M₀ 0)
  refine ⟨max (n * M * T) (2 * T ^ 2 * (n * n) * (c₀ * (2 * T)) + 2 * n ^ 2 * M ^ 2 * T), ?_⟩
  intro X B L U hX hX1 hU h_step_54005 hle
  have hT : 0 ≤ T := (norm_nonneg _).trans (hX.2.1.2.1 0 (by simp))
  have aux_sym_568 : ∀ z ∈ closedBall (0 : ℂ) 1, (X z, L z) ∈ K := fun z hz =>
    ⟨hX.2.1.2.1 z hz, hX.2.2.2.2.1 z hz, MeasureComplexNs8.le_of_complex_dist_lem_4 hX hz⟩
  have h_step_45307 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, AnalyticAt ℂ (fun t => U t j a) z := fun z hz j a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU z hz) j) a
  have h_step_37978 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun t => B t a) z := fun z hz a =>
    analyticAt_pi_iff.1 (hX.2.2.1.1 z hz) a
  have h_step_51552 : ∀ z, ((Matrix.of (U z)).conjTranspose * Matrix.of (U z)).trace.re = ∑ a, ∑ j, ‖U z j a‖ ^ 2 := by
    intro z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have h_step_50472 : ∀ z, mvpolyTraceComplexDef σ c β (X z, L z) =
      aux_sym_1914 (X z) ^ β * (Matrix.of (mvpolyComplexDef_12 σ c L X z)).trace.re := fun z => rfl
  have h_step_36366 : ∀ z ∈ sphere (0 : ℂ) 1, ∑ a, ∑ j, ‖U z j a‖ ^ 2 = mvpolyTraceComplexDef σ c β (X z, L z) := by
    intro z hz
    rw [h_step_50472, hX1 z hz, one_pow, one_mul, ← h_step_54005 z hz, h_step_51552]
  have h_step_35108 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, ‖U z j a‖ ≤ M := by
    intro z hz j a
    have hd : DiffContOnCl ℂ (fun t => U t j a) (ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact fun t ht => (h_step_45307 t ht j a).differentiableAt.differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun t ht => ?_)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 : ‖U t j a‖ ^ 2 ≤ ∑ a, ∑ j, ‖U t j a‖ ^ 2 :=
      calc ‖U t j a‖ ^ 2 ≤ ∑ j, ‖U t j a‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖U t j a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ j, ‖U t j a‖ ^ 2) (fun a _ => by positivity)
            (Finset.mem_univ a)
    have h2 : ∑ a, ∑ j, ‖U t j a‖ ^ 2 ≤ max M₀ 0 := by
      have := h_step_7816 _ (aux_sym_568 t (sphere_subset_closedBall ht))
      rw [Real.norm_eq_abs] at this
      rw [h_step_36366 t ht]
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans h2))
  have aux_sym_7333 : 0 ≤ M := Real.sqrt_nonneg _
  have hb : AnalyticOnNhd ℂ (aux_sym_5633 U B) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun j => ?_
    show AnalyticAt ℂ (fun t => ∑ a, U t j a • B t a) z
    exact Finset.analyticAt_fun_sum _ fun a _ => (h_step_45307 z hz j a).smul (h_step_37978 z hz a)
  have aux_sym_9715 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖aux_sym_5633 U B z‖ ≤ n * M * T := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    calc ‖aux_sym_5633 U B z j‖ ≤ ∑ a, ‖U z j a • B z a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, M * T := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]
          exact mul_le_mul (h_step_35108 z hz j a) ((norm_le_pi_norm (B z) a).trans (hX.2.2.1.2.1 z hz)) (norm_nonneg _) aux_sym_7333
      _ = n * M * T := by simp [Finset.sum_const, mul_assoc]
  set e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  set F : ℂ → AuxStruct22 (n * n) := fun t m => U t (e m).1 (e m).2 with h_step_29193
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F z := fun z hz =>
    analyticAt_pi_iff.2 fun m => h_step_45307 z hz _ _
  have aux_sym_10493 : ∀ f : Fin n → Fin n → ℝ, ∑ m, f (e m).1 (e m).2 = ∑ a, ∑ j, f j a := by
    intro f
    rw [e.sum_comp (fun p => f p.1 p.2), Fintype.sum_prod_type, Finset.sum_comm]
  have h_step_49557 : ∀ t, aux_sym_1914 (F t) = ∑ a, ∑ j, ‖U t j a‖ ^ 2 := fun t => aux_sym_10493 fun j a => ‖U t j a‖ ^ 2
  have h_step_23571 : ∀ z ∈ closedBall (0 : ℂ) 1,
      aux_sym_1914 (deriv F z) = ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖ ^ 2 := by
    intro z hz
    rw [deriv_pi fun m => (h_step_45307 z hz _ _).differentiableAt]
    exact aux_sym_10493 fun j a => ‖deriv (fun t => U t j a) z‖ ^ 2
  set g : ℂ → AuxStruct22 N × (Fin (n + 1) → AuxStruct22 N) := fun t => (X t, L t) with h_step_45057
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun z hz => (hX.2.1.1 z hz).prod (hX.2.2.2.1 z hz)
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => aux_sym_1914 (F t)) z := fun z hz =>
    (aux_lem_2878.contDiffAt.of_le aux_le_lem_9461).comp z ((hF z hz).contDiffAt.restrict_scalars ℝ)
  have hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => mvpolyTraceComplexDef σ c β (g t)) z := fun z hz =>
    (aux_sym_4595 _ (aux_sym_568 z hz)).comp z ((hg z hz).contDiffAt.restrict_scalars ℝ)
  have h_step_30468 : ∀ z a, aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 σ c L X z)) (Pi.single a 1) =
      (Matrix.of (mvpolyComplexDef_12 σ c L X z) a a).re := by
    intro z a
    simp [aux_sym_1413, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h_step_27897 : ∀ z a, aux_sym_1914 ((Matrix.of (U z)).mulVec (Pi.single a 1)) = ∑ j, ‖U z j a‖ ^ 2 := by
    intro z a
    simp [aux_sym_1914, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hwu : ∀ z ∈ ball (0 : ℂ) 1, mvpolyTraceComplexDef σ c β (g z) ≤ aux_sym_1914 (F z) := by
    intro z hz
    rw [h_step_45057, h_step_50472, h_step_49557, Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.diag_apply, ← h_step_30468, ← h_step_27897]
    exact hle z (ball_subset_closedBall hz) _
  have hI := MeasureIntegrableNs32.integral_complex_le_lem_16 hG hu hw hwu fun z hz => by rw [h_step_49557]; exact h_step_36366 z hz
  have h_step_48086 := h_step_37913 g hg aux_sym_568
  have hgd : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ 2 * T := by
    have h_step_33693 := integrable_deriv_of_complex_lem_7 hX.2.1.1
    have h_step_26368 := integrable_deriv_of_complex_lem_7 hX.2.2.2.1
    have hp : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 := by
      intro z hz
      have hz' := ball_subset_closedBall hz
      have hd : deriv g z = (deriv X z, deriv L z) :=
        ((hX.2.1.1 z hz').differentiableAt.hasDerivAt.prodMk (hX.2.2.2.1 z hz').differentiableAt.hasDerivAt).deriv
      rw [hd, Prod.norm_def]
      rcases le_total ‖deriv X z‖ ‖deriv L z‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖deriv X z‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖deriv L z‖]
    have h_step_24291 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := h_step_33693.add h_step_26368
    calc ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
          setIntegral_mono_on (integrable_deriv_of_complex_lem_7 hg) h_step_24291 measurableSet_ball hp
      _ = (∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2 :=
          integral_add h_step_33693 h_step_26368
      _ ≤ T + T := add_le_add hX.2.1.2.2 hX.2.2.2.2.2
      _ = 2 * T := by ring
  have aux_sym_4641 : ∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv F z) ≤ c₀ * (2 * T) := by
    rw [setIntegral_congr_fun measurableSet_ball fun z hz =>
      (MeasureIntegrableNs50.deriv_eq_of_complex_analytic_lem_6 hL (hF z (ball_subset_closedBall hz))).symm]
    exact hI.trans (h_step_48086.trans (mul_le_mul_of_nonneg_left hgd hc₀))
  have aux_sym_2202 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (aux_sym_5633 U B) z‖ ^ 2 ≤
      2 * T ^ 2 * (n * n) * aux_sym_1914 (deriv F z) + 2 * n ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h_step_14542 : HasDerivAt B (deriv B z) z := (hX.2.2.1.1 z hz').differentiableAt.hasDerivAt
    have hd : HasDerivAt (aux_sym_5633 U B)
        (fun j => ∑ a, (U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a)) z := by
      refine hasDerivAt_pi.2 fun j => ?_
      exact HasDerivAt.fun_sum fun a _ =>
        ((h_step_45307 z hz' j a).differentiableAt.hasDerivAt).smul (hasDerivAt_pi.1 h_step_14542 a)
    rw [hd.deriv]
    set D := ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖
    have hD0 : 0 ≤ D := by positivity
    have hj : ∀ j, ‖∑ a, (U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a)‖ ≤
        n * M * ‖deriv B z‖ + T * D := by
      intro j
      calc _ ≤ ∑ a, ‖U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a‖ := norm_sum_le _ _
        _ ≤ ∑ a, (M * ‖deriv B z‖ + T * ‖deriv (fun t => U t j a) z‖) := Finset.sum_le_sum fun a _ => by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              exact mul_le_mul (h_step_35108 z hz' j a) (norm_le_pi_norm _ a) (norm_nonneg _) aux_sym_7333
            · rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (B z) a).trans (hX.2.2.1.2.1 z hz'))
                (norm_nonneg _)
        _ = n * M * ‖deriv B z‖ + T * ∑ a, ‖deriv (fun t => U t j a) z‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ n * M * ‖deriv B z‖ + T * D := by
            have hs : ∑ a, ‖deriv (fun t => U t j a) z‖ ≤ D := Finset.sum_le_sum fun a _ =>
              Finset.single_le_sum (f := fun j => ‖deriv (fun t => U t j a) z‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ j)
            nlinarith [mul_le_mul_of_nonneg_left hs hT]
    have hnorm : ‖(fun j => ∑ a, (U z j a • deriv B z a + deriv (fun t => U t j a) z • B z a) :
        Fin n → AuxStruct22 N)‖ ≤ n * M * ‖deriv B z‖ + T * D :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hj
    have h_step_9034 : D ^ 2 ≤ (n * n : ℝ) * aux_sym_1914 (deriv F z) := by
      rw [h_step_23571 z hz']
      exact sum_le_lem_103 fun a j => ‖deriv (fun t => U t j a) z‖
    have h2 := mul_le_mul_of_nonneg_left h_step_9034 (by positivity : (0 : ℝ) ≤ 2 * T ^ 2)
    calc _ ≤ (n * M * ‖deriv B z‖ + T * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * (T ^ 2 * D ^ 2) + 2 * (n ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2) := by
          nlinarith [sq_nonneg (n * M * ‖deriv B z‖ - T * D)]
      _ ≤ _ := by nlinarith
  have hA := (MeasureIntegrableNs46.integrable_deriv_of_complex_lem_9 (fun z hz => hF z hz)).const_mul (2 * T ^ 2 * (n * n : ℝ))
  have hB := (integrable_deriv_of_complex_lem_7 hX.2.2.1.1).const_mul (2 * (n : ℝ) ^ 2 * M ^ 2)
  have hI2 : ∫ z in ball (0 : ℂ) 1, (2 * T ^ 2 * (n * n : ℝ) * aux_sym_1914 (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2) = 2 * T ^ 2 * (n * n : ℝ) * (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv F z)) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv B z‖ ^ 2 := by
    rw [integral_add hA hB]
    rw [integral_const_mul, integral_const_mul]
  refine ⟨hb, fun z hz => (aux_sym_9715 z hz).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hAB : IntegrableOn (fun z => 2 * T ^ 2 * (n * n : ℝ) * aux_sym_1914 (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv B z‖ ^ 2) (ball 0 1) := hA.add hB
  refine (setIntegral_mono_on (integrable_deriv_of_complex_lem_7 hb) hAB measurableSet_ball aux_sym_2202).trans ?_
  rw [hI2]
  have h1 : 0 ≤ 2 * T ^ 2 * (n * n : ℝ) := by positivity
  have h2 : 0 ≤ 2 * (n : ℝ) ^ 2 * M ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left aux_sym_4641 h1) (mul_le_mul_of_nonneg_left hX.2.2.1.2.2 h2)

end aux_sym_5167.AuxNs5459.AuxNs1796
