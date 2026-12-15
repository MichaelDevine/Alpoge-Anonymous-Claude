import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1960CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq
import Proofs.ConvexMeasure.ConvexMeasureNs1376Cont62
import Proofs.ConvexMeasure.ConvexMeasureNs2166ContEq50
import Proofs.ConvexMeasure.ConvexMeasureNs1996NormLe182

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1178

open Arithmetic2.Hyperbolic.PolynomialRingsNs1856 Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs1960

variable {N n R P : ℕ}

private theorem mvpoly_poly_eq_zero_lem_126 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous (d + 1)) :
    MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  exact hp.coeff_eq_zero (by simp)

private theorem euclid_eq_of_mvpoly_poly_lem_2 {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ContDiff ℝ ∞ fun w : ι → ℂ => MvPolynomial.eval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℂ i)

private theorem cont_eq_lem_50 : ContDiff ℝ ∞ (matrixNormSumDef : Space2 N → ℝ) := by
  have : (matrixNormSumDef : Space2 N → ℝ) = fun v => ∑ i, ‖v i‖ ^ 2 := rfl
  rw [this]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem polynomial_rings_eq_zero_lem_158 {y : Space2 N} (h : matrixNormSumDef y = 0) : y = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖y i‖).1 h
  funext i
  simpa using this i (Finset.mem_univ i)

private theorem convex_measure_eq_lem_1744 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E}
    {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) : ContDiffAt ℝ k (fun x => star (f x)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x hf

private theorem mvpoly_poly_ne_zero_lem_286 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

private theorem convex_measure_eq_of_mvpoly_poly_lem_6 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space2 N} (hy : y ≠ 0)
    (i k : Fin R) : ContDiffAt ℝ ∞ (fun y : Space2 N => mvpolyPolyMatrixDef_26 c y i k) y := by
  have hn : matrixNormSumDef y ≠ 0 := fun h => hy (polynomial_rings_eq_zero_lem_158 h)
  have core_arithmetic_prop_lem_2620 : ContDiffAt ℝ ∞ (fun y : Space2 N => fun q : Fin N × Fin N => y q.1 * star (y q.2) / (matrixNormSumDef y : ℂ)) y := by
    rw [contDiffAt_pi]
    intro q
    have h1 : ContDiffAt ℝ ∞ (fun y : Space2 N => y q.1 * star (y q.2)) y :=
      (contDiff_apply ℝ ℂ q.1).contDiffAt.mul (convex_measure_eq_lem_1744 (contDiff_apply ℝ ℂ q.2).contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun y : Space2 N => (((matrixNormSumDef y)⁻¹ : ℝ) : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (cont_eq_lem_50.contDiffAt.inv hn)
    have h3 : (fun y : Space2 N => y q.1 * star (y q.2) / (matrixNormSumDef y : ℂ)) =
        fun y : Space2 N => y q.1 * star (y q.2) * (((matrixNormSumDef y)⁻¹ : ℝ) : ℂ) := by
      funext y
      simp [div_eq_mul_inv]
    rw [h3]
    exact h1.mul h2
  exact (euclid_eq_of_mvpoly_poly_lem_2 (c i k)).contDiffAt.comp y core_arithmetic_prop_lem_2620

private def matrixMvpolyPolyDef_8 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) (ℓ : Fin (n + 1) → Space2 P) :
    Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => ℓ a.succ ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)

private def mvpolyPolyDef_908 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (p : Space2 N × (Fin (n + 1) → Space2 P)) : ℝ :=
  matrixNormSumDef p.1 ^ β * ((matrixMvpolyPolyDef_8 σ p.1 p.2).conjTranspose * mvpolyPolyMatrixDef_26 c p.1 * matrixMvpolyPolyDef_8 σ p.1 p.2).trace.re

private theorem convex_measure_prop_of_mvpoly_poly_lem_8 (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {p : Space2 N × (Fin (n + 1) → Space2 P)}
    (hp : p.1 ≠ 0) : ContDiffAt ℝ 2 (mvpolyPolyDef_908 σ c β) p := by
  have hS : ∀ i a, ContDiffAt ℝ 2 (fun p : Space2 N × (Fin (n + 1) → Space2 P) => matrixMvpolyPolyDef_8 σ p.1 p.2 i a) p := by
    intro i a
    simp only [matrixMvpolyPolyDef_8, Matrix.of_apply, dotProduct]
    exact ContDiffAt.sum fun l _ =>
      (((contDiff_apply ℝ ℂ l).comp ((contDiff_apply ℝ (Space2 P) a.succ).comp contDiff_snd)).mul
        ((euclid_eq_of_mvpoly_poly_lem_2 (σ i l)).comp contDiff_fst)).contDiffAt.of_le mvpoly_poly_ne_zero_lem_286
  have hC : ∀ i k, ContDiffAt ℝ 2 (fun p : Space2 N × (Fin (n + 1) → Space2 P) => mvpolyPolyMatrixDef_26 c p.1 i k) p :=
    fun i k => ((convex_measure_eq_of_mvpoly_poly_lem_6 c hp i k).comp p contDiffAt_fst).of_le mvpoly_poly_ne_zero_lem_286
  have matrix_linear_mem_lem_1702 : ContDiffAt ℝ 2 (fun p : Space2 N × (Fin (n + 1) → Space2 P) =>
      ((matrixMvpolyPolyDef_8 σ p.1 p.2).conjTranspose * mvpolyPolyMatrixDef_26 c p.1 * matrixMvpolyPolyDef_8 σ p.1 p.2).trace) p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun k _ =>
      (ContDiffAt.sum fun i _ => (convex_measure_eq_lem_1744 (hS i a)).mul (hC i k)).mul (hS k a)
  exact ((cont_eq_lem_50.comp contDiff_fst).contDiffAt.of_le mvpoly_poly_ne_zero_lem_286).pow β |>.mul
    (Complex.reCLM.contDiff.contDiffAt.comp p matrix_linear_mem_lem_1702)

private theorem integrable_deriv_eq_of_analytic_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    fun z hz => ((hf z hz).deriv.continuousAt.norm.pow 2).continuousWithinAt).mono_set ball_subset_closedBall

private theorem sum_le_lem_374 (y : Fin n → Fin n → ℝ) :
    (∑ a, ∑ j, y a j) ^ 2 ≤ (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by
  calc (∑ a, ∑ j, y a j) ^ 2 ≤ n * ∑ a, (∑ j, y a j) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => ∑ j, y a j)
    _ ≤ n * ∑ a, (n * ∑ j, y a j ^ 2) := by
        gcongr with a
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => y a j)
    _ = (n * n : ℝ) * ∑ a, ∑ j, y a j ^ 2 := by rw [← Finset.mul_sum]; ring

theorem analytic_matrix_exists_of_mvpoly_poly_lem_2 (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) (C : Pair N n)
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (T : ℝ) :
    ∃ T', ∀ (X : ℂ → Space2 N) (c : ℂ → Fin n → Space2 C.R) (L : ℂ → Fin (n + 1) → Space2 C.P)
      (U : ℂ → Fin n → Fin n → ℂ), C.IsMatrixLinearMemPred36 T X c L → (∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) →
      AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ sphere (0 : ℂ) 1,
        (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyPolyDef_576 C.value h L X z)) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
        matrixNormSumDef (X z) ^ β * convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 C.value h L X z)) w ≤ matrixNormSumDef ((Matrix.of (U z)).mulVec w)) →
      IsAnalyticDerivNormLePred T' (finrankSubmoduleSubmoduleDef U c) := by
  classical
  set K : Set (Space2 N × (Fin (n + 1) → Space2 C.P)) :=
    {p | ‖p.1‖ ≤ T ∧ ‖p.2‖ ≤ T ∧ ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) = 1}
  have hK0 : ∀ p ∈ K, p.1 ≠ 0 := by
    rintro p ⟨-, -, hp⟩ h0
    rw [h0] at hp
    simp only [mvpoly_poly_eq_zero_lem_126 (C.degrees.2.2 _), mul_zero, Finset.sum_const_zero] at hp
    exact zero_ne_one hp
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : Continuous fun p : Space2 N × (Fin (n + 1) → Space2 C.P) => ‖p.1‖ := continuous_norm.comp continuous_fst
      have h2 : Continuous fun p : Space2 N × (Fin (n + 1) → Space2 C.P) => ‖p.2‖ := continuous_norm.comp continuous_snd
      have h3 : Continuous fun p : Space2 N × (Fin (n + 1) → Space2 C.P) =>
          ∑ a, p.2 0 a * MvPolynomial.eval p.1 (C.euler a) :=
        continuous_finsetSum _ fun a _ => by
          have he := (euclid_eq_of_mvpoly_poly_lem_2 (C.euler a)).continuous
          fun_prop
      exact (isClosed_le h1 continuous_const).inter ((isClosed_le h2 continuous_const).inter
        (isClosed_eq h3 continuous_const))
    · refine isBounded_iff_forall_norm_le.2 ⟨T, fun p hp => ?_⟩
      rw [Prod.norm_def]
      exact max_le hp.1 hp.2.1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ p ∈ K, ContDiffAt ℝ 2 (mvpolyPolyDef_908 C.value h β) p := fun p hp =>
    convex_measure_prop_of_mvpoly_poly_lem_8 C.value h β (hK0 p hp)
  obtain ⟨M₀, h_step_hyp_8892⟩ := hKc.exists_bound_of_continuousOn (f := mvpolyPolyDef_908 C.value h β)
    fun p hp => (polynomial_rings_eq_of_mvpoly_poly_lem_560 p hp).continuousAt.continuousWithinAt
  obtain ⟨c₀, hc₀, h_step_hyp_42924⟩ := ConvexMeasureNs2166.analytic_deriv_le_of_compact_lem hL hKc polynomial_rings_eq_of_mvpoly_poly_lem_560
  set M := Real.sqrt (max M₀ 0)
  refine ⟨max (n * M * T) (2 * T ^ 2 * (n * n) * (c₀ * (2 * T)) + 2 * n ^ 2 * M ^ 2 * T), ?_⟩
  intro X c L U hX hX1 hU h_mem_hyp_4184 hle
  have hT : 0 ≤ T := (norm_nonneg _).trans (hX.2.1.2.1 0 (by simp))
  have core_arithmetic_eq_lem_712 : ∀ z ∈ closedBall (0 : ℂ) 1, (X z, L z) ∈ K := by
    intro z hz
    refine ⟨hX.2.1.2.1 z hz, hX.2.2.2.2.1 z hz, ?_⟩
    have hd := (hX.1 z hz).2 0 0
    simpa [Pair.mvpolyPolyCoeffDef, dotProduct] using hd
  have h_mem_hyp_3502 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, AnalyticAt ℂ (fun t => U t j a) z := fun z hz j a =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU z hz) j) a
  have h_step_hyp_42998 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a, AnalyticAt ℂ (fun t => c t a) z := fun z hz a =>
    analyticAt_pi_iff.1 (hX.2.2.1.1 z hz) a
  have h_step_hyp_58252 : ∀ z, ((Matrix.of (U z)).conjTranspose * Matrix.of (U z)).trace.re = ∑ a, ∑ j, ‖U z j a‖ ^ 2 := by
    intro z
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  have h_step_hyp_57022 : ∀ z, mvpolyPolyDef_908 C.value h β (X z, L z) =
      matrixNormSumDef (X z) ^ β * (Matrix.of (mvpolyPolyDef_576 C.value h L X z)).trace.re := fun z => rfl
  have h_step_hyp_41202 : ∀ z ∈ sphere (0 : ℂ) 1, ∑ a, ∑ j, ‖U z j a‖ ^ 2 = mvpolyPolyDef_908 C.value h β (X z, L z) := by
    intro z hz
    rw [h_step_hyp_57022, hX1 z hz, one_pow, one_mul, ← h_mem_hyp_4184 z hz, h_step_hyp_58252]
  have h_step_hyp_39754 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j a, ‖U z j a‖ ≤ M := by
    intro z hz j a
    have hd : DiffContOnCl ℂ (fun t => U t j a) (ball 0 1) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact fun t ht => (h_mem_hyp_3502 t ht j a).differentiableAt.differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun t ht => ?_)
      (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rw [frontier_ball (0 : ℂ) one_ne_zero] at ht
    have h1 : ‖U t j a‖ ^ 2 ≤ ∑ a, ∑ j, ‖U t j a‖ ^ 2 :=
      calc ‖U t j a‖ ^ 2 ≤ ∑ j, ‖U t j a‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖U t j a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ j, ‖U t j a‖ ^ 2) (fun a _ => by positivity)
            (Finset.mem_univ a)
    have h2 : ∑ a, ∑ j, ‖U t j a‖ ^ 2 ≤ max M₀ 0 := by
      have := h_step_hyp_8892 _ (core_arithmetic_eq_lem_712 t (sphere_subset_closedBall ht))
      rw [Real.norm_eq_abs] at this
      rw [h_step_hyp_41202 t ht]
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h1.trans h2))
  have prop_fld_1538 : 0 ≤ M := Real.sqrt_nonneg _
  have hb : AnalyticOnNhd ℂ (finrankSubmoduleSubmoduleDef U c) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun j => ?_
    show AnalyticAt ℂ (fun t => ∑ a, U t j a • c t a) z
    exact Finset.analyticAt_fun_sum _ fun a _ => (h_mem_hyp_3502 z hz j a).smul (h_step_hyp_42998 z hz a)
  have core_arithmetic_prop_lem_3428 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖finrankSubmoduleSubmoduleDef U c z‖ ≤ n * M * T := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    calc ‖finrankSubmoduleSubmoduleDef U c z j‖ ≤ ∑ a, ‖U z j a • c z a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin n, M * T := Finset.sum_le_sum fun a _ => by
          rw [norm_smul]
          exact mul_le_mul (h_step_hyp_39754 z hz j a) ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz)) (norm_nonneg _) prop_fld_1538
      _ = n * M * T := by simp [Finset.sum_const, mul_assoc]
  set e : Fin (n * n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  set F : ℂ → Space2 (n * n) := fun t m => U t (e m).1 (e m).2 with h_step_hyp_33128
  have hF : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F z := fun z hz =>
    analyticAt_pi_iff.2 fun m => h_mem_hyp_3502 z hz _ _
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ f : Fin n → Fin n → ℝ, ∑ m, f (e m).1 (e m).2 = ∑ a, ∑ j, f j a := by
    intro f
    rw [e.sum_comp (fun p => f p.1 p.2), Fintype.sum_prod_type, Finset.sum_comm]
  have h_step_hyp_55962 : ∀ t, matrixNormSumDef (F t) = ∑ a, ∑ j, ‖U t j a‖ ^ 2 := fun t => matrix_linear_exists_of_mvpoly_poly_lem_80 fun j a => ‖U t j a‖ ^ 2
  have h_eq_hyp_4166 : ∀ z ∈ closedBall (0 : ℂ) 1,
      matrixNormSumDef (deriv F z) = ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖ ^ 2 := by
    intro z hz
    rw [deriv_pi fun m => (h_mem_hyp_3502 z hz _ _).differentiableAt]
    exact matrix_linear_exists_of_mvpoly_poly_lem_80 fun j a => ‖deriv (fun t => U t j a) z‖ ^ 2
  set g : ℂ → Space2 N × (Fin (n + 1) → Space2 C.P) := fun t => (X t, L t) with h_step_hyp_50890
  have hg : AnalyticOnNhd ℂ g (closedBall 0 1) := fun z hz => (hX.2.1.1 z hz).prod (hX.2.2.2.1 z hz)
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => matrixNormSumDef (F t)) z := fun z hz =>
    (cont_eq_lem_50.contDiffAt.of_le mvpoly_poly_ne_zero_lem_286).comp z ((hF z hz).contDiffAt.restrict_scalars ℝ)
  have hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => mvpolyPolyDef_908 C.value h β (g t)) z := fun z hz =>
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (core_arithmetic_eq_lem_712 z hz)).comp z ((hg z hz).contDiffAt.restrict_scalars ℝ)
  have h_step_hyp_34564 : ∀ z a, convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 C.value h L X z)) (Pi.single a 1) =
      (Matrix.of (mvpolyPolyDef_576 C.value h L X z) a a).re := by
    intro z a
    simp [convexMeasureDef_116, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h_cont_hyp_126 : ∀ z a, matrixNormSumDef ((Matrix.of (U z)).mulVec (Pi.single a 1)) = ∑ j, ‖U z j a‖ ^ 2 := by
    intro z a
    simp [matrixNormSumDef, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hwu : ∀ z ∈ ball (0 : ℂ) 1, mvpolyPolyDef_908 C.value h β (g z) ≤ matrixNormSumDef (F z) := by
    intro z hz
    rw [h_step_hyp_50890, h_step_hyp_57022, h_step_hyp_55962, Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Matrix.diag_apply, ← h_step_hyp_34564, ← h_cont_hyp_126]
    exact hle z (ball_subset_closedBall hz) _
  have hI := ConvexMeasureNs1376.integral_le_lem_156 hG hu hw hwu fun z hz => by rw [h_step_hyp_55962]; exact h_step_hyp_41202 z hz
  have h_eq_hyp_8394 := h_step_hyp_42924 g hg core_arithmetic_eq_lem_712
  have hgd : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ 2 * T := by
    have h_step_hyp_38152 := integrable_deriv_eq_of_analytic_lem_4 hX.2.1.1
    have h_eq_hyp_4546 := integrable_deriv_eq_of_analytic_lem_4 hX.2.2.2.1
    have hp : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 := by
      intro z hz
      have hz' := ball_subset_closedBall hz
      have hd : deriv g z = (deriv X z, deriv L z) :=
        ((hX.2.1.1 z hz').differentiableAt.hasDerivAt.prodMk (hX.2.2.2.1 z hz').differentiableAt.hasDerivAt).deriv
      rw [hd, Prod.norm_def]
      rcases le_total ‖deriv X z‖ ‖deriv L z‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖deriv X z‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖deriv L z‖]
    have h_step_hyp_27468 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := h_step_hyp_38152.add h_eq_hyp_4546
    calc ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) :=
          setIntegral_mono_on (integrable_deriv_eq_of_analytic_lem_4 hg) h_step_hyp_27468 measurableSet_ball hp
      _ = (∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2 :=
          integral_add h_step_hyp_38152 h_eq_hyp_4546
      _ ≤ T + T := add_le_add hX.2.1.2.2 hX.2.2.2.2.2
      _ = 2 * T := by ring
  have val_fld_2760 : ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv F z) ≤ c₀ * (2 * T) := by
    rw [setIntegral_congr_fun measurableSet_ball fun z hz =>
      (ConvexMeasureNs2166.deriv_eq_lem_612 hL (hF z (ball_subset_closedBall hz))).symm]
    exact hI.trans (h_eq_hyp_8394.trans (mul_le_mul_of_nonneg_left hgd hc₀))
  have matrix_linear_exists_lem_288 : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (finrankSubmoduleSubmoduleDef U c) z‖ ^ 2 ≤
      2 * T ^ 2 * (n * n) * matrixNormSumDef (deriv F z) + 2 * n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h_step_hyp_16512 : HasDerivAt c (deriv c z) z := (hX.2.2.1.1 z hz').differentiableAt.hasDerivAt
    have hd : HasDerivAt (finrankSubmoduleSubmoduleDef U c)
        (fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)) z := by
      refine hasDerivAt_pi.2 fun j => ?_
      exact HasDerivAt.fun_sum fun a _ =>
        ((h_mem_hyp_3502 z hz' j a).differentiableAt.hasDerivAt).smul (hasDerivAt_pi.1 h_step_hyp_16512 a)
    rw [hd.deriv]
    set D := ∑ a, ∑ j, ‖deriv (fun t => U t j a) z‖
    have hD0 : 0 ≤ D := by positivity
    have hj : ∀ j, ‖∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a)‖ ≤
        n * M * ‖deriv c z‖ + T * D := by
      intro j
      calc _ ≤ ∑ a, ‖U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a‖ := norm_sum_le _ _
        _ ≤ ∑ a, (M * ‖deriv c z‖ + T * ‖deriv (fun t => U t j a) z‖) := Finset.sum_le_sum fun a _ => by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]
              exact mul_le_mul (h_step_hyp_39754 z hz' j a) (norm_le_pi_norm _ a) (norm_nonneg _) prop_fld_1538
            · rw [norm_smul, mul_comm]
              exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (c z) a).trans (hX.2.2.1.2.1 z hz'))
                (norm_nonneg _)
        _ = n * M * ‖deriv c z‖ + T * ∑ a, ‖deriv (fun t => U t j a) z‖ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
        _ ≤ n * M * ‖deriv c z‖ + T * D := by
            have hs : ∑ a, ‖deriv (fun t => U t j a) z‖ ≤ D := Finset.sum_le_sum fun a _ =>
              Finset.single_le_sum (f := fun j => ‖deriv (fun t => U t j a) z‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ j)
            nlinarith [mul_le_mul_of_nonneg_left hs hT]
    have hnorm : ‖(fun j => ∑ a, (U z j a • deriv c z a + deriv (fun t => U t j a) z • c z a) :
        Fin n → Space2 C.R)‖ ≤ n * M * ‖deriv c z‖ + T * D :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hj
    have h_le_hyp_2474 : D ^ 2 ≤ (n * n : ℝ) * matrixNormSumDef (deriv F z) := by
      rw [h_eq_hyp_4166 z hz']
      exact sum_le_lem_374 fun a j => ‖deriv (fun t => U t j a) z‖
    have h2 := mul_le_mul_of_nonneg_left h_le_hyp_2474 (by positivity : (0 : ℝ) ≤ 2 * T ^ 2)
    calc _ ≤ (n * M * ‖deriv c z‖ + T * D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * (T ^ 2 * D ^ 2) + 2 * (n ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) := by
          nlinarith [sq_nonneg (n * M * ‖deriv c z‖ - T * D)]
      _ ≤ _ := by nlinarith
  have hA := (ConvexMeasureNs1996.integrable_deriv_eq_of_analytic_lem_10 (fun z hz => hF z hz)).const_mul (2 * T ^ 2 * (n * n : ℝ))
  have hB := (integrable_deriv_eq_of_analytic_lem_4 hX.2.2.1.1).const_mul (2 * (n : ℝ) ^ 2 * M ^ 2)
  have hI2 : ∫ z in ball (0 : ℂ) 1, (2 * T ^ 2 * (n * n : ℝ) * matrixNormSumDef (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) = 2 * T ^ 2 * (n * n : ℝ) * (∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv F z)) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 := by
    rw [integral_add hA hB]
    rw [integral_const_mul, integral_const_mul]
  refine ⟨hb, fun z hz => (core_arithmetic_prop_lem_3428 z hz).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hAB : IntegrableOn (fun z => 2 * T ^ 2 * (n * n : ℝ) * matrixNormSumDef (deriv F z) +
      2 * (n : ℝ) ^ 2 * M ^ 2 * ‖deriv c z‖ ^ 2) (ball 0 1) := hA.add hB
  refine (setIntegral_mono_on (integrable_deriv_eq_of_analytic_lem_4 hb) hAB measurableSet_ball matrix_linear_exists_lem_288).trans ?_
  rw [hI2]
  have h1 : 0 ≤ 2 * T ^ 2 * (n * n : ℝ) := by positivity
  have h2 : 0 ≤ 2 * (n : ℝ) ^ 2 * M ^ 2 := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left val_fld_2760 h1) (mul_le_mul_of_nonneg_left hX.2.2.1.2.2 h2)

end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1178
