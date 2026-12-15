import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs474ConvexMeasureEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.Log2

open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs968.ConvexMeasureNs474

private theorem convex_measure_ne_zero_lem_140 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem cont_eq_lem_56 {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => matrixNormSumDef v := by
  unfold matrixNormSumDef; fun_prop

private theorem cont_matrix_det_ne_zero_lem {N k : ℕ} : Continuous fun B : Fin k → Space2 N => matrixMatrixDef_4 B := by
  unfold matrixMatrixDef_4
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private theorem cont_eq_lem_50 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => matrixNormSumDef y) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem tensor_liouville_lt_lem_26 {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold matrixNormSumDef
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem matrix_linear_eq_lem_10854 {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem mvpoly_poly_eq_lem_776 {N : ℕ} {X : ℂ → Space2 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (matrix_linear_eq_lem_10854 hX i)

private theorem matrix_linear_eq_lem_1160 {N k : ℕ} {B : ℂ → Fin k → Space2 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => mvpolyPolyMvpolyDef (B w) α) z := by
  have h : (fun w => mvpolyPolyMvpolyDef (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [mvpolyPolyMvpolyDef, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact matrix_linear_eq_lem_10854 (matrix_linear_eq_lem_10854 hB (σ i)) (α i)

private theorem matrix_linear_eq_lem_5894 {N n : ℕ} (C : Pair N n) {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R}
    {z : ℂ} (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w => C.mvpolyPolyCoeffDef (X w) (c w)) z := by
  refine AnalyticAt.pi fun b => ?_
  cases b using Fin.cases with
  | zero =>
    simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_zero]
    exact AnalyticAt.pi fun a => mvpoly_poly_eq_lem_776 hX _
  | succ j =>
    simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ]
    exact AnalyticAt.pi fun l => Finset.analyticAt_fun_sum _ fun i _ =>
      (matrix_linear_eq_lem_10854 (matrix_linear_eq_lem_10854 hc j) i).mul (mvpoly_poly_eq_lem_776 hX _)

private theorem log_le_of_analytic_lem (hL : IsMatrixExistsPred148) (hD : IsLogNormIntegralMemPred) (hG : CoreArithmeticStruct482) {N : ℕ}
    {w : ℂ → Space2 N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (coeff_ne_zero_of_val_lem : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (matrixNormSumDef (w 0)) ≤ Real.circleAverage (fun z => Real.log (matrixNormSumDef (w z))) 0 1 := by
  have hf : ∀ y : Space2 N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : Space2 N => Real.log (matrixNormSumDef y)) y := fun y hy =>
    (cont_eq_lem_50.contDiffAt.of_le (by norm_cast)).log (tensor_liouville_lt_lem_26 hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (matrixNormSumDef (w z))) z := fun z hz =>
    (hf (w z) (coeff_ne_zero_of_val_lem z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have h_eq_hyp_4424 := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      derivDef_60 (fun z => Real.log (matrixNormSumDef (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h_le_hyp_790 : derivDef_60 (fun z => Real.log (matrixNormSumDef (w z))) z 1 =
        derivDef_60 (fun y : Space2 N => Real.log (matrixNormSumDef y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (Space2 N) (fun y => Real.log (matrixNormSumDef y)) w z 1 (hf (w z) (coeff_ne_zero_of_val_lem z hz')) (hw z hz')
    have h_step_hyp_43902 := ((hG N 0).2 (w z) (coeff_ne_zero_of_val_lem z hz')).2 (fderiv ℂ w z 1)
    have diff_on_diff_exists_lem_8 : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [h_le_hyp_790, h_step_hyp_43902.1]
    exact mul_nonneg (mul_nonneg (by positivity) diff_on_diff_exists_lem_8) h_step_hyp_43902.2.1
  linarith

private theorem log_le_of_analytic_lin_indep_lem (hL : IsMatrixExistsPred148) (hD : IsLogNormIntegralMemPred) (hG : CoreArithmeticStruct482) {N k : ℕ}
    {B : ℂ → Fin k → Space2 N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (coeff_ne_zero_of_val_lem : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (matrixMatrixDef_4 (B 0)) ≤ Real.circleAverage (fun z => Real.log (matrixMatrixDef_4 (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → Space2 (Fintype.card (Fin k → Fin N)) := fun z β => mvpolyPolyMvpolyDef (B z) (eqv.symm β)
  have h_step_hyp_9926 : ∀ z, (k.factorial : ℝ) * matrixMatrixDef_4 (B z) = matrixNormSumDef (w z) := fun z => by
    have h_step_hyp_41780 : matrixNormSumDef (w z) = matrixNormSumDef (mvpolyPolyMvpolyDef (B z)) := by
      unfold matrixNormSumDef
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [h_step_hyp_41780]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < matrixMatrixDef_4 (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (coeff_ne_zero_of_val_lem z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => matrix_linear_eq_lem_1160 (hB z hz) _
  have h_lt_hyp_888 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < matrixNormSumDef (w z) := fun z hz => by
    rw [← h_step_hyp_9926 z]
    exact mul_pos hfac (hpos z hz)
  have h_abs_eq_hyp_10 : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := h_lt_hyp_888 z hz
    rw [h] at h1
    simp [matrixNormSumDef] at h1
  have diff_on_diff_exists_lem_8 : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (matrixMatrixDef_4 (B z)) = Real.log (matrixNormSumDef (w z)) - Real.log k.factorial := fun z hz => by
    rw [← h_step_hyp_9926 z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (matrixNormSumDef (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((cont_eq_lem_50.continuous.continuousAt.comp (hw z hz').continuousAt).log (h_lt_hyp_888 z hz').ne').continuousWithinAt
  have key := log_le_of_analytic_lem hL hD hG hw h_abs_eq_hyp_10
  rw [diff_on_diff_exists_lem_8 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (matrixNormSumDef (w z)) - Real.log k.factorial)
    (fun z hz => diff_on_diff_exists_lem_8 z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem complex_analytic_eq_lem_674 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) {X : ℂ → Space2 N}
    {B : ℂ → Fin k → Space2 P} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => derivDef_2 l (X w) (B w)) z := by
  unfold derivDef_2
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  exact analyticAt_const.mul ((matrix_linear_eq_lem_10854 hX i).mul (matrix_linear_eq_lem_1160 hB α))

private theorem mvpoly_poly_eq_lem_864 {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
    (c : ℂ) (y : Space2 N) : MvPolynomial.eval (c • y) Q = c ^ e * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : e = ∑ i, d i := by
    rw [hQ.degree_eq_sum_deg_support hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← IsPolyCoeffNatDegLePred6]
  ring

private theorem norm_le_lem_182 {N : ℕ} (c : ℂ) (y : Space2 N) : matrixNormSumDef (c • y) = ‖c‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem abelian_heights_eq_zero_lem_126 {M n : ℕ} {C : Pair (M + 1) n} {Z : CombinatoricsGraphNs30 n} (u : ComplexAnalyticNs16 C Z) {p : Space2 n × ℂ}
    (hp : p ∈ Z.matrix_linear_nonempty_lem_12) : Z.artin_galois_eq_lem_56 u.num 1 p 0 = 1 := by
  have h := hp.2
  simp only [CombinatoricsGraphNs30.artin_galois_eq_lem_56, u.num_zero, abelianHeightsDef_36]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem det_sum_eq_of_matrix_lem_36 {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → Space2 N) (α : Fin k → Fin N) :
    mvpolyPolyMvpolyDef (fun a => ∑ b, A a b • F b) α = A.det * mvpolyPolyMvpolyDef F α := by
  unfold mvpolyPolyMvpolyDef
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem det_sum_eq_of_matrix_lem_38 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (y : Space2 N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → Space2 P) :
    derivDef_2 l y (fun a => ∑ b, A a b • F b) = A.det * derivDef_2 l y F := by
  simp only [derivDef_2, det_sum_eq_of_matrix_lem_36, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem matrix_linear_eq_lem_4862 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (c : ℂ) (y : Space2 N)
    (F : Fin k → Space2 P) : derivDef_2 l (c • y) F = c * derivDef_2 l y F := by
  simp only [derivDef_2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem matrix_linear_prop_of_coeff_norm_lem (hG : CoreArithmeticStruct482) (hPL : IsSumIffPred8) {M n : ℕ} {C : Pair (M + 1) n} {Z : CombinatoricsGraphNs30 n}
    (u : ComplexAnalyticNs16 C Z) {MatrixLinearNs2072 : ℝ}
    (hBc : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ W, W = C.mvpolyPolyCoeffDef (Z.artin_galois_eq_lem_56 u.num 1 p) (fun j => Z.artin_galois_eq_lem_56 (u.lift j) 1 p) →
      matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) * matrixMatrixDef_4 W ≤ MatrixLinearNs2072 * (‖derivDef_2 u.coeff (Z.artin_galois_eq_lem_56 u.num 1 p) W‖ ^ 2 * (1 + matrixNormSumDef p.1)) ∧
      ‖derivDef_2 u.coeff (Z.artin_galois_eq_lem_56 u.num 1 p) W‖ ^ 2 * (1 + matrixNormSumDef p.1) ≤ MatrixLinearNs2072 * (matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) * matrixMatrixDef_4 W))
    {y : Space2 (M + 1)} {c : Fin n → Space2 C.R} (hy : C.LinearRecurrenceNs4 y c) {q : Space2 n × ℂ}
    (hq : q ∈ Z.matrix_linear_nonempty_lem_12) (polynomial_rings_eq_lem_3176 : y = y 0 • Z.artin_galois_eq_lem_56 u.num 1 q) :
    matrixNormSumDef y * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) ≤ MatrixLinearNs2072 * (‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y c)‖ ^ 2 * (1 + matrixNormSumDef q.1)) ∧
      ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y c)‖ ^ 2 * (1 + matrixNormSumDef q.1) ≤ MatrixLinearNs2072 * (matrixNormSumDef y * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)) := by
  obtain ⟨hyp, -⟩ := hy
  set x := Z.artin_galois_eq_lem_56 u.num 1 q with h_step_hyp_6264
  set L : Fin n → Space2 C.R := fun j => Z.artin_galois_eq_lem_56 (u.lift j) 1 q with h_log_abs_hyp_20
  set F := C.mvpolyPolyCoeffDef x L with h_step_hyp_33128
  have hxb : C.LinearRecurrenceNs4 x L := (u.basis q hq).2
  have hl : y 0 ≠ 0 := fun h => hyp.1 (by rw [polynomial_rings_eq_lem_3176, h, zero_smul])
  have mvpoly_poly_supp_mem_lem_114 : ∀ {d : ℕ} {Q : MvPolynomial (Fin (M + 1)) ℂ}, Q.IsHomogeneous d →
      MvPolynomial.eval y Q = y 0 ^ d * MvPolynomial.eval x Q := fun hQ => by
    rw [show MvPolynomial.eval y _ = MvPolynomial.eval (y 0 • x) _ from congrArg (MvPolynomial.eval · _) polynomial_rings_eq_lem_3176]
    exact mvpoly_poly_eq_lem_864 hQ _ _
  have hF0 : F 0 = fun a => MvPolynomial.eval x (C.euler a) := by simp [h_step_hyp_33128, Pair.mvpolyPolyCoeffDef]
  have h_eq_hyp_8408 : ∀ b, schemes_curves_prop_lem_8 C.value x b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    obtain ⟨a₀, a, h1, -⟩ := ((hPL _ _ C x hxb.1).2.1 L hxb).1 b
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
    simp [h_step_hyp_33128, h_log_abs_hyp_20, Pair.mvpolyPolyCoeffDef]
  have h_mem_hyp_2074 : ∀ b, C.mvpolyPolyCoeffDef y c b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    cases b using Fin.cases with
    | zero =>
      have h : C.mvpolyPolyCoeffDef y c 0 = y 0 ^ (C.k + 1) • F 0 := by
        rw [hF0]; funext a; simp [Pair.mvpolyPolyCoeffDef, mvpoly_poly_supp_mem_lem_114 (C.degrees.2.2 a)]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ j =>
      have h : C.mvpolyPolyCoeffDef y c j.succ = y 0 ^ (C.e + C.k) • schemes_curves_prop_lem_8 C.value x (c j) := by
        funext l
        simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ, schemes_curves_prop_lem_8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mvpoly_poly_supp_mem_lem_114 (C.degrees.2.1 i l)]; ring
      rw [h]
      exact Submodule.smul_mem _ _ (h_eq_hyp_8408 _)
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_mem_hyp_2074 a)
  have hB : C.mvpolyPolyCoeffDef y c = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have h_step_hyp_9926 : matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) = ‖(Matrix.of A).det‖ ^ 2 * matrixMatrixDef_4 F := by
    rw [hB]
    exact ((hG C.P (n + 1)).1 F).2.2 (Matrix.of A)
  have h_step_hyp_18170 : derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y c) = (Matrix.of A).det * (y 0 * derivDef_2 u.coeff x F) := by
    have h := det_sum_eq_of_matrix_lem_38 u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← matrix_linear_eq_lem_4862, ← polynomial_rings_eq_lem_3176]
  have hn : matrixNormSumDef y = ‖y 0‖ ^ 2 * matrixNormSumDef x := by
    calc matrixNormSumDef y = matrixNormSumDef (y 0 • x) := congrArg matrixNormSumDef polynomial_rings_eq_lem_3176
      _ = _ := norm_le_lem_182 _ _
  obtain ⟨h1, h2⟩ := hBc q hq F rfl
  have hP : ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y c)‖ ^ 2 =
      (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖derivDef_2 u.coeff x F‖ ^ 2 := by
    rw [h_step_hyp_18170, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc matrixNormSumDef y * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (matrixNormSumDef x * matrixMatrixDef_4 F) := by
          rw [hn, h_step_hyp_9926]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (MatrixLinearNs2072 * (‖derivDef_2 u.coeff x F‖ ^ 2 * (1 + matrixNormSumDef q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = MatrixLinearNs2072 * (‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y c)‖ ^ 2 * (1 + matrixNormSumDef q.1)) := by rw [hP]; ring
  · calc ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y c)‖ ^ 2 * (1 + matrixNormSumDef q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖derivDef_2 u.coeff x F‖ ^ 2 * (1 + matrixNormSumDef q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (MatrixLinearNs2072 * (matrixNormSumDef x * matrixMatrixDef_4 F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = MatrixLinearNs2072 * (matrixNormSumDef y * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)) := by rw [hn, h_step_hyp_9926]; ring

private theorem matrix_linear_prop_of_mvpoly_poly_lem_154 (hG : CoreArithmeticStruct482) (hPL : IsSumIffPred8) {M n e m j : ℕ} {C : Pair (M + 1) n}
    {Z : CombinatoricsGraphNs30 n} (u : ComplexAnalyticNs16 C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c MatrixLinearNs2072 : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ W, W = C.mvpolyPolyCoeffDef (Z.artin_galois_eq_lem_56 u.num 1 p) (fun j => Z.artin_galois_eq_lem_56 (u.lift j) 1 p) →
      matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) * matrixMatrixDef_4 W ≤ MatrixLinearNs2072 * (‖derivDef_2 u.coeff (Z.artin_galois_eq_lem_56 u.num 1 p) W‖ ^ 2 * (1 + matrixNormSumDef p.1)) ∧
      ‖derivDef_2 u.coeff (Z.artin_galois_eq_lem_56 u.num 1 p) W‖ ^ 2 * (1 + matrixNormSumDef p.1) ≤ MatrixLinearNs2072 * (matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) * matrixMatrixDef_4 W))
    (hcov : ∀ y ∈ C.matrix_linear_nonempty_lem_12, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.matrix_linear_nonempty_lem_12, y = y 0 • Z.artin_galois_eq_lem_56 u.num 1 p)
    (hbound : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖MvPolynomial.eval (Z.artin_galois_eq_lem_56 u.num 1 p) A‖ ^ 2 *
        matrixNormSumDef (Z.artin_galois_eq_lem_56 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * ‖MvPolynomial.eval (Z.artin_galois_eq_lem_56 u.num 1 p) B‖ ^ 2 * (1 + matrixNormSumDef p.1) ^ j)
    {y : Space2 (M + 1)} {b : Fin n → Space2 C.R} (hy : C.LinearRecurrenceNs4 y b) (h_step_hyp_22250 : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y b)‖ ^ (2 * j) *
        matrixNormSumDef y ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * MatrixLinearNs2072 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * (((n + 1) * (C.k + 1) + 1) * m)) *
        (matrixNormSumDef y * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y b)) ^ j := by
  obtain ⟨q, hq, polynomial_rings_eq_lem_3176⟩ := hcov y hy.1 h_step_hyp_22250
  set x := Z.artin_galois_eq_lem_56 u.num 1 q with h_step_hyp_6264
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have h_step_hyp_49166 : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) polynomial_rings_eq_lem_3176]
    exact mvpoly_poly_eq_lem_864 hA _ _
  have h_mvpoly_poly_hyp_160 : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) polynomial_rings_eq_lem_3176]
    exact mvpoly_poly_eq_lem_864 hB _ _
  have hn : matrixNormSumDef y = ‖y 0‖ ^ 2 * matrixNormSumDef x := by
    calc matrixNormSumDef y = matrixNormSumDef (y 0 • x) := congrArg matrixNormSumDef polynomial_rings_eq_lem_3176
      _ = _ := norm_le_lem_182 _ _
  have hb := hbound q hq
  have hpc := (matrix_linear_prop_of_coeff_norm_lem hG hPL u hBc hy hq polynomial_rings_eq_lem_3176).2
  have hs : 0 ≤ ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y b)‖ ^ 2 * (1 + matrixNormSumDef q.1) := by
    have := convex_measure_ne_zero_lem_140 q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y b)‖ ^ (2 * j) * matrixNormSumDef y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y b)‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * matrixNormSumDef x ^ E) := by
        rw [h_step_hyp_49166, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y b)‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + matrixNormSumDef q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) *
          (‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y b)‖ ^ 2 * (1 + matrixNormSumDef q.1)) ^ j := by
        rw [h_mvpoly_poly_hyp_160, norm_mul, norm_pow, mul_pow (‖derivDef_2 u.coeff y (C.mvpolyPolyCoeffDef y b)‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (MatrixLinearNs2072 * (matrixNormSumDef y * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y b))) ^ j := by
        gcongr
    _ = c * MatrixLinearNs2072 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (matrixNormSumDef y * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y b)) ^ j := by
        rw [mul_pow]
        ring

private theorem combinatorics_graph_le_lem_1326 {m j δ K t E κ h_step_hyp_37772 h_step_hyp_59760 h_step_hyp_31942 h_step_hyp_40046 h_step_hyp_7206 h_step_hyp_24910 a P b c q : ℝ} (hE : E = (K + 1) * m)
    (ht : t = (1 + δ) * m - j) (matrix_linear_exists_lem_1318 : 0 ≤ t) (hj : 0 ≤ j) (matrix_eq_zero_lem_168 : h_step_hyp_24910 ≤ h_step_hyp_31942) (hS : h_step_hyp_24910 = a + j * P - b)
    (hP : h_step_hyp_59760 + h_step_hyp_37772 ≤ c + 2 * P + q) (hg : h_step_hyp_37772 ≤ h_step_hyp_40046) (hn : h_step_hyp_59760 ≤ h_step_hyp_7206) :
    m * ((1 + δ) * h_step_hyp_37772 - (K - δ) * h_step_hyp_59760) - (-E * h_step_hyp_59760 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * h_step_hyp_31942 + t * (h_step_hyp_40046 + h_step_hyp_7206) - κ := by
  subst hE ht
  linarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) matrix_linear_exists_lem_1318]

set_option maxHeartbeats 400000 in
theorem matrix_linear_eq_lem_12454 : ConvexMeasureNs968 := by
  intro hL hD hG hPL M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨MatrixLinearNs2072, hBc⟩ := u.compare
  set x := Z.artin_galois_eq_lem_56 u.num 1 p with h_step_hyp_6264
  have hxb : C.LinearRecurrenceNs4 x fun j => Z.artin_galois_eq_lem_56 (u.lift j) 1 p := (u.basis p hp).2
  have hx0 : x 0 = 1 := abelian_heights_eq_zero_lem_126 u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, h_ne_zero_hyp_872⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < matrixNormSumDef x := tensor_liouville_lt_lem_26 hxb.1.1
  have hgp : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x fun j => Z.artin_galois_eq_lem_56 (u.lift j) 1 p) := ((hG _ _).1 _).2.1.2 hxb.2
  have hnp : 0 < 1 + matrixNormSumDef p.1 := by linarith [convex_measure_ne_zero_lem_140 p.1]
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval x A‖ ^ 2 * matrixNormSumDef x ^ E := mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + matrixNormSumDef p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have h_lt_hyp_668 : 0 < MatrixLinearNs2072 := by
    have h1 := (hBc p hp _ rfl).1
    by_contra h
    push Not at h
    have : MatrixLinearNs2072 * (‖derivDef_2 u.coeff x (C.mvpolyPolyCoeffDef x fun j => Z.artin_galois_eq_lem_56 (u.lift j) 1 p)‖ ^ 2 * (1 + matrixNormSumDef p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set κ := c * MatrixLinearNs2072 ^ j with hκ
  have h_lt_hyp_1132 : 0 < κ := mul_pos hc (pow_pos h_lt_hyp_668 _)
  set A₁ := -(E : ℝ) * Real.log (matrixNormSumDef x) + j * (Real.log MatrixLinearNs2072 + Real.log (1 + matrixNormSumDef p.1)) -
    2 * Real.log ‖MvPolynomial.eval x A‖ + 2 * Real.log ‖MvPolynomial.eval x B‖ + Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X IsCoreArithmeticLtPred24 hX hcb h_step_hyp_61424 h_le_hyp_11880
  have polynomial_rings_eq_lem_148 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (h_le_hyp_11880 z hz).1.1
  set W : ℂ → Fin (n + 1) → Space2 C.P := fun z => C.mvpolyPolyCoeffDef (X z) (IsCoreArithmeticLtPred24 z) with h_eq_hyp_5796
  have hW : AnalyticOnNhd ℂ W (closedBall 0 1) := fun z hz => matrix_linear_eq_lem_5894 C (hX z hz) (hcb z hz)
  have h_mem_hyp_3436 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (W z) := fun z hz => (h_le_hyp_11880 z hz).2
  have h_card_eq_hyp_30 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have h_cont_hyp_88 : ContinuousOn W (closedBall 0 1) := hW.continuousOn
  have h_step_hyp_52550 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * derivDef_2 u.coeff (X z) (W z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * derivDef_2 u.coeff (X z) (W z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (mvpoly_poly_eq_lem_776 (hX z hz) A).mul ((complex_analytic_eq_lem_674 u.coeff (hX z hz) (hW z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (mvpoly_poly_eq_lem_776 (hX z hz) B).mul ((matrix_linear_eq_lem_10854 (hX z hz) 0).pow E)
  have h_step_hyp_57186 : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := matrix_linear_prop_of_coeff_norm_lem hG hPL u hBc (y := X 0) (c := IsCoreArithmeticLtPred24 0) (h_le_hyp_11880 0 (by simp)) hp
    (by rw [h_step_hyp_61424, hx0, one_smul])
  rw [h_step_hyp_61424] at hP0
  have hg0 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0)) := by
    have h := ((hG _ _).1 _).2.1.2 (h_le_hyp_11880 0 (by simp)).2
    rwa [h_step_hyp_61424] at h
  have h_ne_hyp_196 : derivDef_2 u.coeff x (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0)) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have h_ne_zero_hyp_1164 : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [h_step_hyp_61424, hx0, one_pow, mul_one]; exact h_ne_zero_hyp_872
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) h_ne_zero_hyp_1164
  have h_ne_zero_hyp_28 : S 0 ≠ 0 := by
    simp only [hS, h_eq_hyp_5796, h_step_hyp_61424]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ h_ne_hyp_196)) ?_
    rw [hx0, one_pow, mul_one]; exact h_ne_zero_hyp_872
  set Φ : ℂ → ℝ := fun z => κ * (matrixNormSumDef (X z) * matrixMatrixDef_4 (W z)) ^ j / matrixNormSumDef (X z) ^ E with hΦ
  have h_mem_hyp_1536 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < matrixNormSumDef (X z) := tensor_liouville_lt_lem_26 (polynomial_rings_eq_lem_148 z hz)
    have h_ne_zero_hyp_186 : 0 < matrixMatrixDef_4 (W z) := ((hG _ _).1 _).2.1.2 (h_mem_hyp_3436 z hz)
    have h_le_hyp_13148 : 0 ≤ Φ z := by positivity
    by_cases h_step_hyp_42790 : MvPolynomial.eval (X z) B = 0
    · simp [hS, h_step_hyp_42790, h_le_hyp_13148]
    obtain ⟨q, hq, polynomial_rings_eq_lem_3176⟩ := hcov (X z) (h_le_hyp_11880 z hz).1 h_step_hyp_42790
    have h_ne_zero_hyp_1718 : X z 0 ≠ 0 := by
      intro h0; apply polynomial_rings_eq_lem_148 z hz; rw [polynomial_rings_eq_lem_3176, h0, zero_smul]
    have finrank_le_lem_260 := matrix_linear_prop_of_mvpoly_poly_lem_154 hG hPL u hA hB hc.le hBc hcov hbound (h_le_hyp_11880 z hz) h_step_hyp_42790
    have h_lt_hyp_842 : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero h_step_hyp_42790 (pow_ne_zero _ h_ne_zero_hyp_1718)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ h_lt_hyp_842 (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * derivDef_2 u.coeff (X z) (W z) ^ j‖ ^ 2 * matrixNormSumDef (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖derivDef_2 u.coeff (X z) (W z)‖ ^ (2 * j) * matrixNormSumDef (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * MatrixLinearNs2072 ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (matrixNormSumDef (X z) * matrixMatrixDef_4 (W z)) ^ j := finrank_le_lem_260
      _ = κ * (matrixNormSumDef (X z) * matrixMatrixDef_4 (W z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring
  set matrixLinearDef_298 : ℂ → ℝ := fun z => Real.log ‖S z‖ with h_finrank_le_hyp_28
  set MatrixLinearNs1324 : ℂ → ℝ := fun z => Real.log (matrixMatrixDef_4 (W z)) with h_step_hyp_54720
  set CoreArithmeticNs1946 : ℂ → ℝ := fun z => Real.log (matrixNormSumDef (X z)) with h_le_hyp_7124
  have h_mem_hyp_1592 : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * matrixLinearDef_298 z ≤ Real.log κ + j * (CoreArithmeticNs1946 z + MatrixLinearNs1324 z) - E * CoreArithmeticNs1946 z := by
    intro z hz h_step_hyp_45532
    have hnz : 0 < matrixNormSumDef (X z) := tensor_liouville_lt_lem_26 (polynomial_rings_eq_lem_148 z hz)
    have h_ne_zero_hyp_186 : 0 < matrixMatrixDef_4 (W z) := ((hG _ _).1 _).2.1.2 (h_mem_hyp_3436 z hz)
    have h1 := Real.log_le_log (by positivity) (h_mem_hyp_1536 z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul h_lt_hyp_1132.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' h_ne_zero_hyp_186.ne'] at h1
    simp only [h_finrank_le_hyp_28, h_le_hyp_7124, h_step_hyp_54720]
    push_cast at h1 ⊢
    linarith
  have h_cont_hyp_246 : ContinuousOn MatrixLinearNs1324 (closedBall 0 1) := fun z hz =>
    (cont_matrix_det_ne_zero_lem.continuousAt.comp_continuousWithinAt (h_cont_hyp_88 z hz)).log
      (((hG _ _).1 _).2.1.2 (h_mem_hyp_3436 z hz)).ne'
  have h_cont_hyp_18 : ContinuousOn CoreArithmeticNs1946 (closedBall 0 1) := fun z hz =>
    (cont_eq_lem_56.continuousAt.comp_continuousWithinAt (h_card_eq_hyp_30 z hz)).log (tensor_liouville_lt_lem_26 (polynomial_rings_eq_lem_148 z hz)).ne'
  have h_integrable_hyp_76 : CircleIntegrable MatrixLinearNs1324 0 1 := (h_cont_hyp_246.mono h_step_hyp_52550).circleIntegrable zero_le_one
  have h_integrable_hyp_166 : CircleIntegrable CoreArithmeticNs1946 0 1 := (h_cont_hyp_18.mono h_step_hyp_52550).circleIntegrable zero_le_one
  have h_integrable_hyp_172 : CircleIntegrable matrixLinearDef_298 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => h_step_hyp_57186 z (h_step_hyp_52550 (by simpa using hz))
  set K : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) with hK
  have h_eq_hyp_8346 : (fun z => C.logDef_16 δ 0 (X z) (IsCoreArithmeticLtPred24 z)) = fun z => (1 + δ) * MatrixLinearNs1324 z - (K - δ) * CoreArithmeticNs1946 z := by
    funext z; simp [Pair.logDef_16, h_step_hyp_54720, h_le_hyp_7124, h_eq_hyp_5796, hK]
  have h_integrable_hyp_40 : CircleIntegrable (fun z => C.logDef_16 δ 0 (X z) (IsCoreArithmeticLtPred24 z)) 0 1 := by
    rw [h_eq_hyp_8346]
    exact (ContinuousOn.sub (continuousOn_const.mul h_cont_hyp_246) (continuousOn_const.mul h_cont_hyp_18)).mono h_step_hyp_52550
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [ht]; linarith
  have h_lt_hyp_344 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_closed_hyp_24 : (E : ℝ) = (K + 1) * m := by simp only [hE, hK]; push_cast; ring
  set R : ℂ → ℝ := fun z => (2 * matrixLinearDef_298 z + t * (MatrixLinearNs1324 z + CoreArithmeticNs1946 z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => matrixLinearDef_298 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_integrable_hyp_172
    have a2 : IntervalIntegrable (fun θ => MatrixLinearNs1324 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_integrable_hyp_76
    have a3 : IntervalIntegrable (fun θ => CoreArithmeticNs1946 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_integrable_hyp_166
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have h_step_hyp_35234 : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ C.logDef_16 δ 0 (X z) (IsCoreArithmeticLtPred24 z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      mvpoly_poly_eq_lem_776 (hX z hz) _
    have h_ne_zero_hyp_280 : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [h_step_hyp_61424, map_mul]; exact mul_ne_zero hAx h_ne_zero_hyp_872
    filter_upwards [discr_eventually_of_analytic_lem hH h_ne_zero_hyp_280, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := h_step_hyp_52550 hzs
    rw [map_mul] at hz
    obtain ⟨h_step_hyp_17798, h_step_hyp_42790⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, polynomial_rings_eq_lem_3176⟩ := hcov (X z) (h_le_hyp_11880 z hzb).1 h_step_hyp_42790
    have h_ne_zero_hyp_1718 : X z 0 ≠ 0 := by
      intro h0; apply polynomial_rings_eq_lem_148 z hzb; rw [polynomial_rings_eq_lem_3176, h0, zero_smul]
    have hPz : derivDef_2 u.coeff (X z) (W z) ≠ 0 := by
      have hc1 := (matrix_linear_prop_of_coeff_norm_lem hG hPL u hBc (h_le_hyp_11880 z hzb) hq polynomial_rings_eq_lem_3176).1
      intro h0
      rw [show W z = C.mvpolyPolyCoeffDef (X z) (IsCoreArithmeticLtPred24 z) from rfl] at h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (tensor_liouville_lt_lem_26 (polynomial_rings_eq_lem_148 z hzb)) (((hG _ _).1 _).2.1.2 (h_mem_hyp_3436 z hzb))]
    have h_step_hyp_45532 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero h_step_hyp_17798 (pow_ne_zero _ hPz)) (mul_ne_zero h_step_hyp_42790 (pow_ne_zero _ h_ne_zero_hyp_1718))
    have h1 := h_mem_hyp_1592 z hzb h_step_hyp_45532
    have h2 : C.logDef_16 δ 0 (X z) (IsCoreArithmeticLtPred24 z) = (1 + δ) * MatrixLinearNs1324 z - (K - δ) * CoreArithmeticNs1946 z := congrFun h_eq_hyp_8346 z
    rw [h2, hR, div_le_iff₀ h_lt_hyp_344]
    rw [h_closed_hyp_24] at h1
    linarith
  have h_eq_hyp_8354 := convex_measure_le_of_discr_integrable_lem iR h_integrable_hyp_40 h_step_hyp_35234
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage matrixLinearDef_298 0 1 +
      t * (Real.circleAverage MatrixLinearNs1324 0 1 + Real.circleAverage CoreArithmeticNs1946 0 1) - Real.log κ) / m :=
    convex_measure_eq_of_integrable_lem_10 h_integrable_hyp_172 h_integrable_hyp_76 h_integrable_hyp_166 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => matrixNormSumDef (X z)) (closedBall 0 1) := cont_eq_lem_56.comp_continuousOn h_card_eq_hyp_30
  have matrix_linear_mem_lem_2216 : ContinuousOn (fun z => matrixMatrixDef_4 (W z)) (closedBall 0 1) := cont_matrix_det_ne_zero_lem.comp_continuousOn h_cont_hyp_88
  have h_cont_hyp_42 : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul matrix_linear_mem_lem_2216).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (tensor_liouville_lt_lem_26 (polynomial_rings_eq_lem_148 z hz)).ne'
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h_cont_hyp_42
  have h_nat_deg_hyp_62 : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K', fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := h_mem_hyp_1536 z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK' z hz)
      nlinarith [le_max_right 1 K']
  have matrix_eq_zero_lem_168 : Real.log ‖S 0‖ ≤ Real.circleAverage matrixLinearDef_298 0 1 := log_norm_le_lem_4 h_step_hyp_57186 hS0 h_ne_zero_hyp_28 h_nat_deg_hyp_62
  have h_step_hyp_55716 : CoreArithmeticNs1946 0 ≤ Real.circleAverage CoreArithmeticNs1946 0 1 := log_le_of_analytic_lem hL hD hG hX polynomial_rings_eq_lem_148
  have h_le_hyp_724 : MatrixLinearNs1324 0 ≤ Real.circleAverage MatrixLinearNs1324 0 1 := log_le_of_analytic_lin_indep_lem hL hD hG hW h_mem_hyp_3436
  have h_step_hyp_29244 : CoreArithmeticNs1946 0 = Real.log (matrixNormSumDef x) := by simp only [h_le_hyp_7124, h_step_hyp_61424]
  have h_log_norm_hyp : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval x A‖ +
      j * Real.log ‖derivDef_2 u.coeff x (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0))‖ - Real.log ‖MvPolynomial.eval x B‖ := by
    have h_step_hyp_57392 : S 0 = MvPolynomial.eval x A * derivDef_2 u.coeff x (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0)) ^ j / MvPolynomial.eval x B := by
      simp only [hS, h_eq_hyp_5796, h_step_hyp_61424, hx0, one_pow, mul_one]
    have h_ne_zero_hyp_1368 : ‖MvPolynomial.eval x A‖ ≠ 0 := norm_ne_zero_iff.2 hAx
    have hB0 : ‖MvPolynomial.eval x B‖ ≠ 0 := norm_ne_zero_iff.2 h_ne_zero_hyp_872
    have h_le_hyp_6594 : ‖derivDef_2 u.coeff x (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0))‖ ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h_ne_hyp_196)
    rw [h_step_hyp_57392, norm_div, norm_mul, norm_pow, Real.log_div (mul_ne_zero h_ne_zero_hyp_1368 h_le_hyp_6594) hB0, Real.log_mul h_ne_zero_hyp_1368 h_le_hyp_6594,
      Real.log_pow]
  have h_log_hyp_206 : Real.log (matrixNormSumDef x) + Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0))) ≤
      Real.log MatrixLinearNs2072 + 2 * Real.log ‖derivDef_2 u.coeff x (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0))‖ + Real.log (1 + matrixNormSumDef p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul h_lt_hyp_668.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_step_hyp_532 : MatrixLinearNs1324 0 = Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x (IsCoreArithmeticLtPred24 0))) := by simp only [h_step_hyp_54720, h_eq_hyp_5796, h_step_hyp_61424]
  have h_step_hyp_34038 : C.logDef_16 δ 0 x (IsCoreArithmeticLtPred24 0) = (1 + δ) * MatrixLinearNs1324 0 - (K - δ) * CoreArithmeticNs1946 0 := by
    rw [← h_step_hyp_61424]; exact congrFun h_eq_hyp_8346 0
  have key : m * ((1 + δ) * MatrixLinearNs1324 0 - (K - δ) * CoreArithmeticNs1946 0) - A₁ ≤
      2 * Real.circleAverage matrixLinearDef_298 0 1 + t * (Real.circleAverage MatrixLinearNs1324 0 1 + Real.circleAverage CoreArithmeticNs1946 0 1) -
        Real.log κ := by
    rw [hA₁, ← h_step_hyp_29244]
    rw [← h_step_hyp_29244, ← h_step_hyp_532] at h_log_hyp_206
    exact combinatorics_graph_le_lem_1326 h_closed_hyp_24 ht matrix_linear_exists_lem_1318 (Nat.cast_nonneg j) matrix_eq_zero_lem_168 h_log_norm_hyp h_log_hyp_206 h_le_hyp_724 h_step_hyp_55716
  rw [h_step_hyp_34038]
  calc (1 + δ) * MatrixLinearNs1324 0 - (K - δ) * CoreArithmeticNs1946 0 - A₁ / m
      = (m * ((1 + δ) * MatrixLinearNs1324 0 - (K - δ) * CoreArithmeticNs1946 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ h_lt_hyp_344.ne']
    _ ≤ (2 * Real.circleAverage matrixLinearDef_298 0 1 + t * (Real.circleAverage MatrixLinearNs1324 0 1 + Real.circleAverage CoreArithmeticNs1946 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key h_lt_hyp_344.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := h_eq_hyp_8354

end Arithmetic2.Hyperbolic.Log2
