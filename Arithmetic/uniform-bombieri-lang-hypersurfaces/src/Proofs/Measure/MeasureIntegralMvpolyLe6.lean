import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureIntegralComplex8

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs376

open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs3153.MeasureIntegralNs2

private theorem aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem continuous_lem_26 {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => aux_sym_1914 v := by
  unfold aux_sym_1914; fun_prop

private theorem continuous_lem_36 {N k : ℕ} : Continuous fun B : Fin k → AuxStruct22 N => aux_decl_156 B := by
  unfold aux_decl_156
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private theorem aux_lem_2878 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => aux_sym_1914 y) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem aux_lt_lem_788 {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold aux_sym_1914
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem complex_analytic_of_norm_lem_10 {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem aux_sym_3368 {N : ℕ} {X : ℂ → AuxStruct22 N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (complex_analytic_of_norm_lem_10 hX i)

private theorem complex_analytic_lem_13 {N k : ℕ} {B : ℂ → Fin k → AuxStruct22 N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => aux_sym_14 (B w) α) z := by
  have h : (fun w => aux_sym_14 (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [aux_sym_14, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact complex_analytic_of_norm_lem_10 (complex_analytic_of_norm_lem_10 hB (σ i)) (α i)

private theorem complex_analytic_lem_60 {N n : ℕ} (C : Pair N n) {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {z : ℂ} (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w => C.aux_sym_77 (X w) (c w)) z := by
  refine AnalyticAt.pi fun b => ?_
  cases b using Fin.cases with
  | zero =>
    simp only [Pair.aux_sym_77, Fin.cons_zero]
    exact AnalyticAt.pi fun a => aux_sym_3368 hX _
  | succ j =>
    simp only [Pair.aux_sym_77, Fin.cons_succ]
    exact AnalyticAt.pi fun l => Finset.analyticAt_fun_sum _ fun i _ =>
      (complex_analytic_of_norm_lem_10 (complex_analytic_of_norm_lem_10 hc j) i).mul (aux_sym_3368 hX _)

private theorem log_le_of_complex_dist_lem_2 (hL : matrixComplexAnalyticDef_2) (hD : integralComplexDistDef) (hG : sum_aux_7) {N : ℕ}
    {w : ℂ → AuxStruct22 N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (aux_sym_8036 : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (aux_sym_1914 (w 0)) ≤ Real.circleAverage (fun z => Real.log (aux_sym_1914 (w z))) 0 1 := by
  have hf : ∀ y : AuxStruct22 N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : AuxStruct22 N => Real.log (aux_sym_1914 y)) y := fun y hy =>
    (aux_lem_2878.contDiffAt.of_le (by norm_cast)).log (aux_lt_lem_788 hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (aux_sym_1914 (w z))) z := fun z hz =>
    (hf (w z) (aux_sym_8036 z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have h_step_25293 := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      aux_sym_3547 (fun z => Real.log (aux_sym_1914 (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h_step_2902 : aux_sym_3547 (fun z => Real.log (aux_sym_1914 (w z))) z 1 =
        aux_sym_3547 (fun y : AuxStruct22 N => Real.log (aux_sym_1914 y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (AuxStruct22 N) (fun y => Real.log (aux_sym_1914 y)) w z 1 (hf (w z) (aux_sym_8036 z hz')) (hw z hz')
    have h_step_38784 := ((hG N 0).2 (w z) (aux_sym_8036 z hz')).2 (fderiv ℂ w z 1)
    have aux_sym_5417 : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [h_step_2902, h_step_38784.1]
    exact mul_nonneg (mul_nonneg (by positivity) aux_sym_5417) h_step_38784.2.1
  linarith

private theorem log_le_of_lin_indep_complex_lem (hL : matrixComplexAnalyticDef_2) (hD : integralComplexDistDef) (hG : sum_aux_7) {N k : ℕ}
    {B : ℂ → Fin k → AuxStruct22 N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (aux_sym_8036 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (aux_decl_156 (B 0)) ≤ Real.circleAverage (fun z => Real.log (aux_decl_156 (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → AuxStruct22 (Fintype.card (Fin k → Fin N)) := fun z β => aux_sym_14 (B z) (eqv.symm β)
  have h_step_8739 : ∀ z, (k.factorial : ℝ) * aux_decl_156 (B z) = aux_sym_1914 (w z) := fun z => by
    have h_step_36865 : aux_sym_1914 (w z) = aux_sym_1914 (aux_sym_14 (B z)) := by
      unfold aux_sym_1914
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [h_step_36865]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < aux_decl_156 (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (aux_sym_8036 z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => complex_analytic_lem_13 (hB z hz) _
  have h_step_22472 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < aux_sym_1914 (w z) := fun z hz => by
    rw [← h_step_8739 z]
    exact mul_pos hfac (hpos z hz)
  have h_step_15790 : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := h_step_22472 z hz
    rw [h] at h1
    simp [aux_sym_1914] at h1
  have aux_sym_5417 : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (aux_decl_156 (B z)) = Real.log (aux_sym_1914 (w z)) - Real.log k.factorial := fun z hz => by
    rw [← h_step_8739 z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (aux_sym_1914 (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((aux_lem_2878.continuous.continuousAt.comp (hw z hz').continuousAt).log (h_step_22472 z hz').ne').continuousWithinAt
  have key := log_le_of_complex_dist_lem_2 hL hD hG hw h_step_15790
  rw [aux_sym_5417 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (aux_sym_1914 (w z)) - Real.log k.factorial)
    (fun z hz => aux_sym_5417 z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem complex_analytic_lem_100 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) {X : ℂ → AuxStruct22 N}
    {B : ℂ → Fin k → AuxStruct22 P} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => aux_sym_71 l (X w) (B w)) z := by
  unfold aux_sym_71
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  exact analyticAt_const.mul ((complex_analytic_of_norm_lem_10 hX i).mul (complex_analytic_lem_13 hB α))

private theorem eval_eq_lem_43 {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
    (c : ℂ) (y : AuxStruct22 N) : MvPolynomial.eval (c • y) Q = c ^ e * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : e = ∑ i, d i := by
    rw [hQ.degree_eq_sum_deg_support hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← aux_sym_8921]
  ring

private theorem aux_eq_lem_2454 {N : ℕ} (c : ℂ) (y : AuxStruct22 N) : aux_sym_1914 (c • y) = ‖c‖ ^ 2 * aux_sym_1914 y := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem eq_of_complex_lem_563 {M n : ℕ} {C : Pair (M + 1) n} {Z : aux_sym_280 n} (u : AuxNs804 C Z) {p : AuxStruct22 n × ℂ}
    (hp : p ∈ Z.aux_sym_8060) : Z.aux_sym_177 u.num 1 p 0 = 1 := by
  have h := hp.2
  simp only [aux_sym_280.aux_sym_177, u.num_zero, aux_sym_636]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem det_sum_eq_of_matrix_lem_18 {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → AuxStruct22 N) (α : Fin k → Fin N) :
    aux_sym_14 (fun a => ∑ b, A a b • F b) α = A.det * aux_sym_14 F α := by
  unfold aux_sym_14
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem det_sum_eq_of_matrix_lem_26 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (y : AuxStruct22 N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → AuxStruct22 P) :
    aux_sym_71 l y (fun a => ∑ b, A a b • F b) = A.det * aux_sym_71 l y F := by
  simp only [aux_sym_71, det_sum_eq_of_matrix_lem_18, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem aux_eq_lem_5749 {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (c : ℂ) (y : AuxStruct22 N)
    (F : Fin k → AuxStruct22 P) : aux_sym_71 l (c • y) F = c * aux_sym_71 l y F := by
  simp only [aux_sym_71, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem norm_coeff_le_of_complex_lem_3 (hG : sum_aux_7) (hPL : auxDef_3803) {M n : ℕ} {C : Pair (M + 1) n} {Z : aux_sym_280 n}
    (u : AuxNs804 C Z) {aux_sym_7990 : ℝ}
    (hBc : ∀ p ∈ Z.aux_sym_8060, ∀ W, W = C.aux_sym_77 (Z.aux_sym_177 u.num 1 p) (fun j => Z.aux_sym_177 (u.lift j) 1 p) →
      aux_sym_1914 (Z.aux_sym_177 u.num 1 p) * aux_decl_156 W ≤ aux_sym_7990 * (‖aux_sym_71 u.coeff (Z.aux_sym_177 u.num 1 p) W‖ ^ 2 * (1 + aux_sym_1914 p.1)) ∧
      ‖aux_sym_71 u.coeff (Z.aux_sym_177 u.num 1 p) W‖ ^ 2 * (1 + aux_sym_1914 p.1) ≤ aux_sym_7990 * (aux_sym_1914 (Z.aux_sym_177 u.num 1 p) * aux_decl_156 W))
    {y : AuxStruct22 (M + 1)} {c : Fin n → AuxStruct22 C.R} (hy : C.AuxNs146 y c) {q : AuxStruct22 n × ℂ}
    (hq : q ∈ Z.aux_sym_8060) (aux_sym_4921 : y = y 0 • Z.aux_sym_177 u.num 1 q) :
    aux_sym_1914 y * aux_decl_156 (C.aux_sym_77 y c) ≤ aux_sym_7990 * (‖aux_sym_71 u.coeff y (C.aux_sym_77 y c)‖ ^ 2 * (1 + aux_sym_1914 q.1)) ∧
      ‖aux_sym_71 u.coeff y (C.aux_sym_77 y c)‖ ^ 2 * (1 + aux_sym_1914 q.1) ≤ aux_sym_7990 * (aux_sym_1914 y * aux_decl_156 (C.aux_sym_77 y c)) := by
  obtain ⟨hyp, -⟩ := hy
  set x := Z.aux_sym_177 u.num 1 q with h_step_5469
  set L : Fin n → AuxStruct22 C.R := fun j => Z.aux_sym_177 (u.lift j) 1 q with h_step_47527
  set F := C.aux_sym_77 x L with h_step_29193
  have hxb : C.AuxNs146 x L := (u.basis q hq).2
  have hl : y 0 ≠ 0 := fun h => hyp.1 (by rw [aux_sym_4921, h, zero_smul])
  have aux_sym_9897 : ∀ {d : ℕ} {Q : MvPolynomial (Fin (M + 1)) ℂ}, Q.IsHomogeneous d →
      MvPolynomial.eval y Q = y 0 ^ d * MvPolynomial.eval x Q := fun hQ => by
    rw [show MvPolynomial.eval y _ = MvPolynomial.eval (y 0 • x) _ from congrArg (MvPolynomial.eval · _) aux_sym_4921]
    exact eval_eq_lem_43 hQ _ _
  have hF0 : F 0 = fun a => MvPolynomial.eval x (C.euler a) := by simp [h_step_29193, Pair.aux_sym_77]
  have h_step_48141 : ∀ b, aux_decl_119 C.value x b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    obtain ⟨a₀, a, h1, -⟩ := ((hPL _ _ C x hxb.1).2.1 L hxb).1 b
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
    simp [h_step_29193, h_step_47527, Pair.aux_sym_77]
  have h_step_26873 : ∀ b, C.aux_sym_77 y c b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    cases b using Fin.cases with
    | zero =>
      have h : C.aux_sym_77 y c 0 = y 0 ^ (C.k + 1) • F 0 := by
        rw [hF0]; funext a; simp [Pair.aux_sym_77, aux_sym_9897 (C.degrees.2.2 a)]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ j =>
      have h : C.aux_sym_77 y c j.succ = y 0 ^ (C.e + C.k) • aux_decl_119 C.value x (c j) := by
        funext l
        simp only [Pair.aux_sym_77, Fin.cons_succ, aux_decl_119, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [aux_sym_9897 (C.degrees.2.1 i l)]; ring
      rw [h]
      exact Submodule.smul_mem _ _ (h_step_48141 _)
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_step_26873 a)
  have hB : C.aux_sym_77 y c = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have h_step_8739 : aux_decl_156 (C.aux_sym_77 y c) = ‖(Matrix.of A).det‖ ^ 2 * aux_decl_156 F := by
    rw [hB]
    exact ((hG C.P (n + 1)).1 F).2.2 (Matrix.of A)
  have h_step_16059 : aux_sym_71 u.coeff y (C.aux_sym_77 y c) = (Matrix.of A).det * (y 0 * aux_sym_71 u.coeff x F) := by
    have h := det_sum_eq_of_matrix_lem_26 u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← aux_eq_lem_5749, ← aux_sym_4921]
  have hn : aux_sym_1914 y = ‖y 0‖ ^ 2 * aux_sym_1914 x := by
    calc aux_sym_1914 y = aux_sym_1914 (y 0 • x) := congrArg aux_sym_1914 aux_sym_4921
      _ = _ := aux_eq_lem_2454 _ _
  obtain ⟨h1, h2⟩ := hBc q hq F rfl
  have hP : ‖aux_sym_71 u.coeff y (C.aux_sym_77 y c)‖ ^ 2 =
      (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖aux_sym_71 u.coeff x F‖ ^ 2 := by
    rw [h_step_16059, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc aux_sym_1914 y * aux_decl_156 (C.aux_sym_77 y c) = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (aux_sym_1914 x * aux_decl_156 F) := by
          rw [hn, h_step_8739]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (aux_sym_7990 * (‖aux_sym_71 u.coeff x F‖ ^ 2 * (1 + aux_sym_1914 q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = aux_sym_7990 * (‖aux_sym_71 u.coeff y (C.aux_sym_77 y c)‖ ^ 2 * (1 + aux_sym_1914 q.1)) := by rw [hP]; ring
  · calc ‖aux_sym_71 u.coeff y (C.aux_sym_77 y c)‖ ^ 2 * (1 + aux_sym_1914 q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖aux_sym_71 u.coeff x F‖ ^ 2 * (1 + aux_sym_1914 q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (aux_sym_7990 * (aux_sym_1914 x * aux_decl_156 F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = aux_sym_7990 * (aux_sym_1914 y * aux_decl_156 (C.aux_sym_77 y c)) := by rw [hn, h_step_8739]; ring

private theorem mvpoly_norm_le_of_complex_lem_8 (hG : sum_aux_7) (hPL : auxDef_3803) {M n e m j : ℕ} {C : Pair (M + 1) n}
    {Z : aux_sym_280 n} (u : AuxNs804 C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c aux_sym_7990 : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.aux_sym_8060, ∀ W, W = C.aux_sym_77 (Z.aux_sym_177 u.num 1 p) (fun j => Z.aux_sym_177 (u.lift j) 1 p) →
      aux_sym_1914 (Z.aux_sym_177 u.num 1 p) * aux_decl_156 W ≤ aux_sym_7990 * (‖aux_sym_71 u.coeff (Z.aux_sym_177 u.num 1 p) W‖ ^ 2 * (1 + aux_sym_1914 p.1)) ∧
      ‖aux_sym_71 u.coeff (Z.aux_sym_177 u.num 1 p) W‖ ^ 2 * (1 + aux_sym_1914 p.1) ≤ aux_sym_7990 * (aux_sym_1914 (Z.aux_sym_177 u.num 1 p) * aux_decl_156 W))
    (hcov : ∀ y ∈ C.aux_sym_8060, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.aux_sym_8060, y = y 0 • Z.aux_sym_177 u.num 1 p)
    (hbound : ∀ p ∈ Z.aux_sym_8060, ‖MvPolynomial.eval (Z.aux_sym_177 u.num 1 p) A‖ ^ 2 *
        aux_sym_1914 (Z.aux_sym_177 u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * ‖MvPolynomial.eval (Z.aux_sym_177 u.num 1 p) B‖ ^ 2 * (1 + aux_sym_1914 p.1) ^ j)
    {y : AuxStruct22 (M + 1)} {b : Fin n → AuxStruct22 C.R} (hy : C.AuxNs146 y b) (h_step_19676 : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖aux_sym_71 u.coeff y (C.aux_sym_77 y b)‖ ^ (2 * j) *
        aux_sym_1914 y ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * aux_sym_7990 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * (((n + 1) * (C.k + 1) + 1) * m)) *
        (aux_sym_1914 y * aux_decl_156 (C.aux_sym_77 y b)) ^ j := by
  obtain ⟨q, hq, aux_sym_4921⟩ := hcov y hy.1 h_step_19676
  set x := Z.aux_sym_177 u.num 1 q with h_step_5469
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have h_step_43492 : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) aux_sym_4921]
    exact eval_eq_lem_43 hA _ _
  have h_step_54030 : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) aux_sym_4921]
    exact eval_eq_lem_43 hB _ _
  have hn : aux_sym_1914 y = ‖y 0‖ ^ 2 * aux_sym_1914 x := by
    calc aux_sym_1914 y = aux_sym_1914 (y 0 • x) := congrArg aux_sym_1914 aux_sym_4921
      _ = _ := aux_eq_lem_2454 _ _
  have hb := hbound q hq
  have hpc := (norm_coeff_le_of_complex_lem_3 hG hPL u hBc hy hq aux_sym_4921).2
  have hs : 0 ≤ ‖aux_sym_71 u.coeff y (C.aux_sym_77 y b)‖ ^ 2 * (1 + aux_sym_1914 q.1) := by
    have := aux_sym_6697 q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖aux_sym_71 u.coeff y (C.aux_sym_77 y b)‖ ^ (2 * j) * aux_sym_1914 y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖aux_sym_71 u.coeff y (C.aux_sym_77 y b)‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * aux_sym_1914 x ^ E) := by
        rw [h_step_43492, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖aux_sym_71 u.coeff y (C.aux_sym_77 y b)‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + aux_sym_1914 q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) *
          (‖aux_sym_71 u.coeff y (C.aux_sym_77 y b)‖ ^ 2 * (1 + aux_sym_1914 q.1)) ^ j := by
        rw [h_step_54030, norm_mul, norm_pow, mul_pow (‖aux_sym_71 u.coeff y (C.aux_sym_77 y b)‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (aux_sym_7990 * (aux_sym_1914 y * aux_decl_156 (C.aux_sym_77 y b))) ^ j := by
        gcongr
    _ = c * aux_sym_7990 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (aux_sym_1914 y * aux_decl_156 (C.aux_sym_77 y b)) ^ j := by
        rw [mul_pow]
        ring

private theorem aux_le_lem_6821 {m j δ K t E κ h_step_33358 h_step_52879 h_step_28166 h_step_35334 h_step_6319 h_step_22052 a P b c q : ℝ} (hE : E = (K + 1) * m)
    (ht : t = (1 + δ) * m - j) (aux_sym_9449 : 0 ≤ t) (hj : 0 ≤ j) (aux_sym_5952 : h_step_22052 ≤ h_step_28166) (hS : h_step_22052 = a + j * P - b)
    (hP : h_step_52879 + h_step_33358 ≤ c + 2 * P + q) (hg : h_step_33358 ≤ h_step_35334) (hn : h_step_52879 ≤ h_step_6319) :
    m * ((1 + δ) * h_step_33358 - (K - δ) * h_step_52879) - (-E * h_step_52879 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * h_step_28166 + t * (h_step_35334 + h_step_6319) - κ := by
  subst hE ht
  linarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) aux_sym_9449]

set_option maxHeartbeats 400000 in
theorem aux_lem_29466 : AuxNs3153 := by
  intro hL hD hG hPL M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨aux_sym_7990, hBc⟩ := u.compare
  set x := Z.aux_sym_177 u.num 1 p with h_step_5469
  have hxb : C.AuxNs146 x fun j => Z.aux_sym_177 (u.lift j) 1 p := (u.basis p hp).2
  have hx0 : x 0 = 1 := eq_of_complex_lem_563 u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, h_step_24503⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < aux_sym_1914 x := aux_lt_lem_788 hxb.1.1
  have hgp : 0 < aux_decl_156 (C.aux_sym_77 x fun j => Z.aux_sym_177 (u.lift j) 1 p) := ((hG _ _).1 _).2.1.2 hxb.2
  have hnp : 0 < 1 + aux_sym_1914 p.1 := by linarith [aux_sym_6697 p.1]
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval x A‖ ^ 2 * aux_sym_1914 x ^ E := mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + aux_sym_1914 p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have h_step_17341 : 0 < aux_sym_7990 := by
    have h1 := (hBc p hp _ rfl).1
    by_contra h
    push Not at h
    have : aux_sym_7990 * (‖aux_sym_71 u.coeff x (C.aux_sym_77 x fun j => Z.aux_sym_177 (u.lift j) 1 p)‖ ^ 2 * (1 + aux_sym_1914 p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set κ := c * aux_sym_7990 ^ j with hκ
  have h_step_28070 : 0 < κ := mul_pos hc (pow_pos h_step_17341 _)
  set A₁ := -(E : ℝ) * Real.log (aux_sym_1914 x) + j * (Real.log aux_sym_7990 + Real.log (1 + aux_sym_1914 p.1)) -
    2 * Real.log ‖MvPolynomial.eval x A‖ + 2 * Real.log ‖MvPolynomial.eval x B‖ + Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X aux_sym_3044 hX hcb h_step_54353 h_step_42629
  have aux_sym_446 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (h_step_42629 z hz).1.1
  set W : ℂ → Fin (n + 1) → AuxStruct22 C.P := fun z => C.aux_sym_77 (X z) (aux_sym_3044 z) with h_step_33335
  have hW : AnalyticOnNhd ℂ W (closedBall 0 1) := fun z hz => complex_analytic_lem_60 C (hX z hz) (hcb z hz)
  have h_step_44664 : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (W z) := fun z hz => (h_step_42629 z hz).2
  have h_step_18364 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have h_step_16388 : ContinuousOn W (closedBall 0 1) := hW.continuousOn
  have h_step_46513 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * aux_sym_71 u.coeff (X z) (W z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * aux_sym_71 u.coeff (X z) (W z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (aux_sym_3368 (hX z hz) A).mul ((complex_analytic_lem_100 u.coeff (hX z hz) (hW z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (aux_sym_3368 (hX z hz) B).mul ((complex_analytic_of_norm_lem_10 (hX z hz) 0).pow E)
  have h_step_50624 : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := norm_coeff_le_of_complex_lem_3 hG hPL u hBc (y := X 0) (c := aux_sym_3044 0) (h_step_42629 0 (by simp)) hp
    (by rw [h_step_54353, hx0, one_smul])
  rw [h_step_54353] at hP0
  have hg0 : 0 < aux_decl_156 (C.aux_sym_77 x (aux_sym_3044 0)) := by
    have h := ((hG _ _).1 _).2.1.2 (h_step_42629 0 (by simp)).2
    rwa [h_step_54353] at h
  have h_step_22978 : aux_sym_71 u.coeff x (C.aux_sym_77 x (aux_sym_3044 0)) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have h_step_31994 : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [h_step_54353, hx0, one_pow, mul_one]; exact h_step_24503
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) h_step_31994
  have h_step_951 : S 0 ≠ 0 := by
    simp only [hS, h_step_33335, h_step_54353]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ h_step_22978)) ?_
    rw [hx0, one_pow, mul_one]; exact h_step_24503
  set Φ : ℂ → ℝ := fun z => κ * (aux_sym_1914 (X z) * aux_decl_156 (W z)) ^ j / aux_sym_1914 (X z) ^ E with hΦ
  have h_step_19040 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < aux_sym_1914 (X z) := aux_lt_lem_788 (aux_sym_446 z hz)
    have h_step_5611 : 0 < aux_decl_156 (W z) := ((hG _ _).1 _).2.1.2 (h_step_44664 z hz)
    have h_step_47373 : 0 ≤ Φ z := by positivity
    by_cases h_step_37778 : MvPolynomial.eval (X z) B = 0
    · simp [hS, h_step_37778, h_step_47373]
    obtain ⟨q, hq, aux_sym_4921⟩ := hcov (X z) (h_step_42629 z hz).1 h_step_37778
    have h_step_46388 : X z 0 ≠ 0 := by
      intro h0; apply aux_sym_446 z hz; rw [aux_sym_4921, h0, zero_smul]
    have aux_sym_8090 := mvpoly_norm_le_of_complex_lem_8 hG hPL u hA hB hc.le hBc hcov hbound (h_step_42629 z hz) h_step_37778
    have h_step_21006 : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero h_step_37778 (pow_ne_zero _ h_step_46388)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ h_step_21006 (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * aux_sym_71 u.coeff (X z) (W z) ^ j‖ ^ 2 * aux_sym_1914 (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖aux_sym_71 u.coeff (X z) (W z)‖ ^ (2 * j) * aux_sym_1914 (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * aux_sym_7990 ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (aux_sym_1914 (X z) * aux_decl_156 (W z)) ^ j := aux_sym_8090
      _ = κ * (aux_sym_1914 (X z) * aux_decl_156 (W z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring
  set aux_sym_2153 : ℂ → ℝ := fun z => Real.log ‖S z‖ with h_step_8232
  set aux_sym_5128 : ℂ → ℝ := fun z => Real.log (aux_decl_156 (W z)) with h_step_48459
  set aux_sym_5109 : ℂ → ℝ := fun z => Real.log (aux_sym_1914 (X z)) with h_step_25519
  have h_step_19867 : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * aux_sym_2153 z ≤ Real.log κ + j * (aux_sym_5109 z + aux_sym_5128 z) - E * aux_sym_5109 z := by
    intro z hz h_step_40194
    have hnz : 0 < aux_sym_1914 (X z) := aux_lt_lem_788 (aux_sym_446 z hz)
    have h_step_5611 : 0 < aux_decl_156 (W z) := ((hG _ _).1 _).2.1.2 (h_step_44664 z hz)
    have h1 := Real.log_le_log (by positivity) (h_step_19040 z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul h_step_28070.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' h_step_5611.ne'] at h1
    simp only [h_step_8232, h_step_25519, h_step_48459]
    push_cast at h1 ⊢
    linarith
  have h_step_48486 : ContinuousOn aux_sym_5128 (closedBall 0 1) := fun z hz =>
    (continuous_lem_36.continuousAt.comp_continuousWithinAt (h_step_16388 z hz)).log
      (((hG _ _).1 _).2.1.2 (h_step_44664 z hz)).ne'
  have h_step_3925 : ContinuousOn aux_sym_5109 (closedBall 0 1) := fun z hz =>
    (continuous_lem_26.continuousAt.comp_continuousWithinAt (h_step_18364 z hz)).log (aux_lt_lem_788 (aux_sym_446 z hz)).ne'
  have h_step_27213 : CircleIntegrable aux_sym_5128 0 1 := (h_step_48486.mono h_step_46513).circleIntegrable zero_le_one
  have h_step_52709 : CircleIntegrable aux_sym_5109 0 1 := (h_step_3925.mono h_step_46513).circleIntegrable zero_le_one
  have h_step_55157 : CircleIntegrable aux_sym_2153 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => h_step_50624 z (h_step_46513 (by simpa using hz))
  set K : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) with hK
  have h_step_47910 : (fun z => C.aux_sym_1459 δ 0 (X z) (aux_sym_3044 z)) = fun z => (1 + δ) * aux_sym_5128 z - (K - δ) * aux_sym_5109 z := by
    funext z; simp [Pair.aux_sym_1459, h_step_48459, h_step_25519, h_step_33335, hK]
  have h_step_16714 : CircleIntegrable (fun z => C.aux_sym_1459 δ 0 (X z) (aux_sym_3044 z)) 0 1 := by
    rw [h_step_47910]
    exact (ContinuousOn.sub (continuousOn_const.mul h_step_48486) (continuousOn_const.mul h_step_3925)).mono h_step_46513
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have aux_sym_9449 : 0 ≤ t := by rw [ht]; linarith
  have h_step_8699 : (0 : ℝ) < m := by exact_mod_cast hm
  have h_step_7328 : (E : ℝ) = (K + 1) * m := by simp only [hE, hK]; push_cast; ring
  set R : ℂ → ℝ := fun z => (2 * aux_sym_2153 z + t * (aux_sym_5128 z + aux_sym_5109 z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => aux_sym_2153 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_step_55157
    have a2 : IntervalIntegrable (fun θ => aux_sym_5128 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_step_27213
    have a3 : IntervalIntegrable (fun θ => aux_sym_5109 (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := h_step_52709
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have h_step_31068 : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ C.aux_sym_1459 δ 0 (X z) (aux_sym_3044 z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      aux_sym_3368 (hX z hz) _
    have h_step_8519 : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [h_step_54353, map_mul]; exact mul_ne_zero hAx h_step_24503
    filter_upwards [complex_eventually_ne_zero_of_dist_lem hH h_step_8519, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := h_step_46513 hzs
    rw [map_mul] at hz
    obtain ⟨h_step_15700, h_step_37778⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, aux_sym_4921⟩ := hcov (X z) (h_step_42629 z hzb).1 h_step_37778
    have h_step_46388 : X z 0 ≠ 0 := by
      intro h0; apply aux_sym_446 z hzb; rw [aux_sym_4921, h0, zero_smul]
    have hPz : aux_sym_71 u.coeff (X z) (W z) ≠ 0 := by
      have hc1 := (norm_coeff_le_of_complex_lem_3 hG hPL u hBc (h_step_42629 z hzb) hq aux_sym_4921).1
      intro h0
      rw [show W z = C.aux_sym_77 (X z) (aux_sym_3044 z) from rfl] at h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (aux_lt_lem_788 (aux_sym_446 z hzb)) (((hG _ _).1 _).2.1.2 (h_step_44664 z hzb))]
    have h_step_40194 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero h_step_15700 (pow_ne_zero _ hPz)) (mul_ne_zero h_step_37778 (pow_ne_zero _ h_step_46388))
    have h1 := h_step_19867 z hzb h_step_40194
    have h2 : C.aux_sym_1459 δ 0 (X z) (aux_sym_3044 z) = (1 + δ) * aux_sym_5128 z - (K - δ) * aux_sym_5109 z := congrFun h_step_47910 z
    rw [h2, hR, div_le_iff₀ h_step_8699]
    rw [h_step_7328] at h1
    linarith
  have h_step_47938 := le_of_complex_eventually_lem_6 iR h_step_16714 h_step_31068
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage aux_sym_2153 0 1 +
      t * (Real.circleAverage aux_sym_5128 0 1 + Real.circleAverage aux_sym_5109 0 1) - Real.log κ) / m :=
    of_complex_lem_310 h_step_55157 h_step_27213 h_step_52709 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => aux_sym_1914 (X z)) (closedBall 0 1) := continuous_lem_26.comp_continuousOn h_step_18364
  have aux_sym_8786 : ContinuousOn (fun z => aux_decl_156 (W z)) (closedBall 0 1) := continuous_lem_36.comp_continuousOn h_step_16388
  have h_step_7858 : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul aux_sym_8786).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (aux_lt_lem_788 (aux_sym_446 z hz)).ne'
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h_step_7858
  have h_step_43592 : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K', fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := h_step_19040 z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK' z hz)
      nlinarith [le_max_right 1 K']
  have aux_sym_5952 : Real.log ‖S 0‖ ≤ Real.circleAverage aux_sym_2153 0 1 := norm_log_le_of_complex_lem_5 h_step_50624 hS0 h_step_951 h_step_43592
  have h_step_49339 : aux_sym_5109 0 ≤ Real.circleAverage aux_sym_5109 0 1 := log_le_of_complex_dist_lem_2 hL hD hG hX aux_sym_446
  have h_step_2695 : aux_sym_5128 0 ≤ Real.circleAverage aux_sym_5128 0 1 := log_le_of_lin_indep_complex_lem hL hD hG hW h_step_44664
  have h_step_25834 : aux_sym_5109 0 = Real.log (aux_sym_1914 x) := by simp only [h_step_25519, h_step_54353]
  have h_step_19224 : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval x A‖ +
      j * Real.log ‖aux_sym_71 u.coeff x (C.aux_sym_77 x (aux_sym_3044 0))‖ - Real.log ‖MvPolynomial.eval x B‖ := by
    have h_step_50805 : S 0 = MvPolynomial.eval x A * aux_sym_71 u.coeff x (C.aux_sym_77 x (aux_sym_3044 0)) ^ j / MvPolynomial.eval x B := by
      simp only [hS, h_step_33335, h_step_54353, hx0, one_pow, mul_one]
    have h_step_37854 : ‖MvPolynomial.eval x A‖ ≠ 0 := norm_ne_zero_iff.2 hAx
    have hB0 : ‖MvPolynomial.eval x B‖ ≠ 0 := norm_ne_zero_iff.2 h_step_24503
    have h_step_23601 : ‖aux_sym_71 u.coeff x (C.aux_sym_77 x (aux_sym_3044 0))‖ ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h_step_22978)
    rw [h_step_50805, norm_div, norm_mul, norm_pow, Real.log_div (mul_ne_zero h_step_37854 h_step_23601) hB0, Real.log_mul h_step_37854 h_step_23601,
      Real.log_pow]
  have h_step_21846 : Real.log (aux_sym_1914 x) + Real.log (aux_decl_156 (C.aux_sym_77 x (aux_sym_3044 0))) ≤
      Real.log aux_sym_7990 + 2 * Real.log ‖aux_sym_71 u.coeff x (C.aux_sym_77 x (aux_sym_3044 0))‖ + Real.log (1 + aux_sym_1914 p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul h_step_17341.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_step_425 : aux_sym_5128 0 = Real.log (aux_decl_156 (C.aux_sym_77 x (aux_sym_3044 0))) := by simp only [h_step_48459, h_step_33335, h_step_54353]
  have h_step_29996 : C.aux_sym_1459 δ 0 x (aux_sym_3044 0) = (1 + δ) * aux_sym_5128 0 - (K - δ) * aux_sym_5109 0 := by
    rw [← h_step_54353]; exact congrFun h_step_47910 0
  have key : m * ((1 + δ) * aux_sym_5128 0 - (K - δ) * aux_sym_5109 0) - A₁ ≤
      2 * Real.circleAverage aux_sym_2153 0 1 + t * (Real.circleAverage aux_sym_5128 0 1 + Real.circleAverage aux_sym_5109 0 1) -
        Real.log κ := by
    rw [hA₁, ← h_step_25834]
    rw [← h_step_25834, ← h_step_425] at h_step_21846
    exact aux_le_lem_6821 h_step_7328 ht aux_sym_9449 (Nat.cast_nonneg j) aux_sym_5952 h_step_19224 h_step_21846 h_step_2695 h_step_49339
  rw [h_step_29996]
  calc (1 + δ) * aux_sym_5128 0 - (K - δ) * aux_sym_5109 0 - A₁ / m
      = (m * ((1 + δ) * aux_sym_5128 0 - (K - δ) * aux_sym_5109 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ h_step_8699.ne']
    _ ≤ (2 * Real.circleAverage aux_sym_2153 0 1 + t * (Real.circleAverage aux_sym_5128 0 1 + Real.circleAverage aux_sym_5109 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key h_step_8699.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := h_step_47938

end aux_sym_5167.AuxNs5459.AuxNs376
