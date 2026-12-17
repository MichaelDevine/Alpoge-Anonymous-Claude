import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix26
import Proofs.MvPolynomial.MvpolyComplexEval6
import Proofs.Measure.MeasureIntegralComplex3
import Proofs.Measure.MeasureMvpolyMatrixEq8
import Proofs.Measure.MeasureMvpolyMatrixNeZero2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs27

open MeasureMvpolyNs26 MvpolyComplexNs5

variable {N n R : ℕ}


private theorem aux_sym_3368 {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (g s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hg i)

private theorem det_complex_of_matrix_lem_12 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) : AnalyticAt ℂ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

private theorem complex_analytic_of_matrix_lem_2 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) (hd : (M t).det ≠ 0) (i j : Fin k) :
    AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_complex_of_matrix_lem_12 h).inv hd).mul (det_complex_of_matrix_lem_12 fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

private theorem aux_lem_2878 {k : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (aux_sym_1914 : AuxStruct22 k → ℝ) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem aux_lt_lem_788 {k : ℕ} {v : AuxStruct22 k} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_1914 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 aux_sym_6589
  have : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ i))

private theorem matrix_eq_of_complex_lem_5 {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (x : AuxStruct22 k) : aux_sym_1413 (S.conjTranspose * M * S) x = aux_sym_1413 M (S.mulVec x) := by
  unfold aux_sym_1413
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem eq_of_matrix_complex_lem_231 {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (x : AuxStruct22 k) :
    aux_sym_1413 (U.conjTranspose * U) x = aux_sym_1914 (U.mulVec x) := by
  have h := matrix_eq_of_complex_lem_5 U 1 x
  rw [Matrix.mul_one] at h
  rw [h]
  unfold aux_sym_1413 aux_sym_1914
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
  norm_cast

private theorem lt_of_matrix_complex_lem {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef) {x : AuxStruct22 k} (hx : x ≠ 0) :
    0 < aux_sym_1413 M x :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos hx)).1

private theorem aux_eq_lem_15540 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    aux_sym_3547 (fun x => u x + w x) z 1 = aux_sym_3547 u z 1 + aux_sym_3547 w z 1 := by
  have aux_sym_398 : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_step_54074 hwx
    exact fderiv_add (h_step_54074.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_step_54001 : DifferentiableAt ℝ (fderiv ℝ w) z := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold aux_sym_3547
  rw [aux_sym_398.fderiv_eq, fderiv_add hdu h_step_54001]
  simp only [add_apply]
  ring

private theorem aux_eq_lem_3933 (a : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    aux_sym_3547 (fun x => a * u x) z 1 = a * aux_sym_3547 u z 1 := by
  have aux_sym_398 : fderiv ℝ (fun x => a * u x) =ᶠ[𝓝 z] a • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with x h_step_54074
    exact fderiv_const_mul (h_step_54074.differentiableAt (by norm_num)) a
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold aux_sym_3547
  rw [aux_sym_398.fderiv_eq, fderiv_const_smul hdu]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem of_complex_lem_880 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → AuxStruct22 k} {t : ℂ}
    {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun s => M s i j) t) (aux_sym_6589 : ∀ i, ContDiffAt ℝ m (fun s => v s i) t) :
    ContDiffAt ℝ m (fun s => aux_sym_1413 (M s) (v s)) t := by
  have h : ContDiffAt ℝ m (fun s => ∑ i, star (v s i) * ∑ j, M s i j * v s j) t :=
    ContDiffAt.sum fun i _ => ((Complex.conjCLE.contDiff.contDiffAt).comp t (aux_sym_6589 i)).mul
      (ContDiffAt.sum fun j _ => (hM i j).mul (aux_sym_6589 j))
  exact Complex.reCLM.contDiff.contDiffAt.comp t h

theorem complex_analytic_ne_zero_of_mvpoly_lem_2 (h_step_28269 : sum_aux_7) (h_step_41740 : complexDef_582) (h_step_48615 : matrixComplexAnalyticDef) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.mvpolyMatrixComplexDef_14 δ φ e σ c) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → AuxStruct22 N) (η : ℂ → AuxStruct22 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.aux_sym_8060 →
        -(β : ℝ) * aux_decl_566 (X z) (deriv X z) ≤ aux_sym_3547 (fun t => Real.log (aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X t)) (η t))) z 1 := by
  obtain ⟨b, aux_sym_989, hb⟩ := MeasureMvpolyNs13.complex_analytic_ne_zero_of_mvpoly_lem h_step_41740 h_step_48615 hc
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη h_step_25833 h_step_48588 => le_trans ?_ (hb X η z hX hη h_step_25833 h_step_48588)⟩
  have hf : 0 ≤ aux_decl_566 (X z) (deriv X z) := (((h_step_28269 N 0).2 (X z) h_step_48588.1).2 (deriv X z)).2.1
  have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
  nlinarith

theorem matrix_complex_le_of_mvpoly_lem_3 (hL : matrixComplexAnalyticDef_2) (hG : integralComplexDistDef) (h_step_28269 : sum_aux_7) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} {β : ℕ}
    (hβ : ∀ (X : ℂ → AuxStruct22 N) (η : ℂ → AuxStruct22 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.aux_sym_8060 →
        -(β : ℝ) * aux_decl_566 (X z) (deriv X z) ≤ aux_sym_3547 (fun t => Real.log (aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X t)) (η t))) z 1)
    {T : ℝ} {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N} {L : ℂ → Fin (n + 1) → AuxStruct22 N}
    (hX : C.auxDef_5547 T X B L) (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1)
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (mvpolyComplexDef_12 σ c L X z)).PosDef)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1))
    (aux_sym_6395 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (h_step_54005 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyComplexDef_12 σ c L X z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      aux_sym_1914 (X z) ^ β * aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 σ c L X z)) w ≤ aux_sym_1914 ((Matrix.of (U z)).mulVec w) := by
  intro z₀ hz₀ w
  by_cases hw : w = 0
  · subst hw
    simp [aux_sym_1413, aux_sym_1914]
  have hunit : ∀ t ∈ closedBall (0 : ℂ) 1, IsUnit (Matrix.of (U t)).det := fun t ht =>
    isUnit_iff_ne_zero.2 (aux_sym_6395 t ht)
  set V : AuxStruct22 n := (Matrix.of (U z₀)).mulVec w with hV
  have hV0 : V ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun v => ((Matrix.of (U z₀))⁻¹).mulVec v) h0
    simpa [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀)] using h1
  set η : ℂ → AuxStruct22 R := fun t => (aux_sym_313 σ L X t).mulVec (((Matrix.of (U t))⁻¹).mulVec V) with hη
  have h_step_31441 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ∈ C.aux_sym_8060 := fun t ht => (hX.1 t ht).1.1
  have h_step_46345 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ≠ 0 := fun t ht => (h_step_31441 t ht).1
  have h_step_36865 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < aux_sym_1914 (X t) := fun t ht => aux_lt_lem_788 (h_step_46345 t ht)
  have h_step_38575 : ∀ t ∈ closedBall (0 : ℂ) 1, ((Matrix.of (U t))⁻¹).mulVec V ≠ 0 := by
    intro t ht h0
    apply hV0
    have h1 := congrArg (fun v => (Matrix.of (U t)).mulVec v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht)] using h1
  have hq : ∀ t, aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X t)) (η t) =
      aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 σ c L X t)) (((Matrix.of (U t))⁻¹).mulVec V) := fun t =>
    (matrix_eq_of_complex_lem_5 _ _ _).symm
  have h_step_27044 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X t)) (η t) := fun t ht => by
    rw [hq]
    exact lt_of_matrix_complex_lem (hpd t ht) (h_step_38575 t ht)
  have h_step_37259 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X t := fun t ht => hX.2.1.1 t ht
  have h_step_29984 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L t := fun t ht => hX.2.2.2.1 t ht
  have h_step_27866 : ∀ t ∈ closedBall (0 : ℂ) 1, ∀ i j, AnalyticAt ℂ (fun s => Matrix.of (U s) i j) t := fun t ht i j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU t ht) i) j
  have h_step_32856 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ η t := by
    intro t ht
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, aux_sym_313, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.mul ?_
      (Finset.analyticAt_fun_sum _ fun b _ => (complex_analytic_of_matrix_lem_2 (h_step_27866 t ht) (aux_sym_6395 t ht) a b).mul analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h_step_29984 t ht) a.succ) k).mul (aux_sym_3368 (h_step_37259 t ht) _)
  have hXC : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ X t := fun t ht =>
    (h_step_37259 t ht).contDiffAt.restrict_scalars ℝ
  have h_step_4248 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X s)) (η s)) t := by
    intro t ht
    have h_step_35614 : ContDiffAt ℝ ∞ (fun s => fun i j => mvpolyMatrixComplexDef_7 c (X s) i j) t :=
      ((MeasureMvpolyNs25.of_mvpoly_complex_lem_18 c).contDiffAt (isOpen_compl_singleton.mem_nhds (h_step_46345 t ht))).comp t (hXC t ht)
    refine (of_complex_lem_880 (M := fun s => mvpolyMatrixComplexDef_7 c (X s)) (fun i j => contDiffAt_pi.1 (contDiffAt_pi.1 h_step_35614 i) j)
      fun i => contDiffAt_pi.1 ((h_step_32856 t ht).contDiffAt.restrict_scalars ℝ) i).of_le ?_
    norm_num
  have aux_sym_10309 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => aux_sym_1914 (X s)) t := fun t ht =>
    aux_lem_2878.contDiffAt.comp t ((hXC t ht).of_le (by norm_num))
  set u : ℂ → ℝ := fun s => Real.log (aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X s)) (η s)) + (β : ℝ) * Real.log (aux_sym_1914 (X s)) with hu
  have h_step_38457 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u t := fun t ht =>
    ((h_step_4248 t ht).log (h_step_27044 t ht).ne').add (contDiffAt_const.mul ((aux_sym_10309 t ht).log (h_step_36865 t ht).ne'))
  have h_step_2902 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ aux_sym_3547 u t 1 := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    have h1 := (h_step_4248 t ht').log (h_step_27044 t ht').ne'
    have h2 := (aux_sym_10309 t ht').log (h_step_36865 t ht').ne'
    rw [hu, aux_eq_lem_15540 h1 (contDiffAt_const.mul h2), aux_eq_lem_3933 _ h2]
    have aux_sym_5417 : aux_sym_3547 (fun s => Real.log (aux_sym_1914 (X s))) t 1 = aux_decl_566 (X t) (deriv X t) := by
      have hf : ContDiffAt ℝ 2 (fun y : AuxStruct22 N => Real.log (aux_sym_1914 y)) (X t) :=
        aux_lem_2878.contDiffAt.log (h_step_36865 t ht').ne'
      have h3 := hL.2.1 ℂ (AuxStruct22 N) (fun y => Real.log (aux_sym_1914 y)) X t 1 hf (h_step_37259 t ht')
      rw [show (fun s => Real.log (aux_sym_1914 (X s))) = (fun y : AuxStruct22 N => Real.log (aux_sym_1914 y)) ∘ X from rfl, h3]
      exact (((h_step_28269 N 0).2 (X t) (h_step_46345 t ht')).2 (deriv X t)).1
    rw [aux_sym_5417]
    have h_step_25833 : η t ≠ 0 := by
      intro h0
      have h4 := h_step_27044 t ht'
      rw [h0] at h4
      simp [aux_sym_1413] at h4
    have h5 := hβ X η t (h_step_37259 t ht') (h_step_32856 t ht') h_step_25833 (h_step_31441 t ht')
    linarith
  have aux_sym_7917 : ∀ t ∈ sphere (0 : ℂ) 1, u t ≤ Real.log (aux_sym_1914 V) := by
    intro t ht
    have ht' := sphere_subset_closedBall ht
    simp only [hu]
    rw [hq, ← h_step_54005 t ht, eq_of_matrix_complex_lem_231, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht'),
      Matrix.one_mulVec, hX1 t ht, Real.log_one, mul_zero, add_zero]
  have hmax := MeasureIntegralNs37.complex_dist_le_lem_3 hL hG h_step_38457 h_step_2902 aux_sym_7917 z₀ hz₀
  have hw' : ((Matrix.of (U z₀))⁻¹).mulVec V = w := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀), Matrix.one_mulVec]
  have hqz := hq z₀
  rw [hw'] at hqz
  have hpos := h_step_27044 z₀ hz₀
  rw [hqz] at hpos
  have h_step_5434 : Real.log (aux_sym_1413 (Matrix.of (mvpolyComplexDef_12 σ c L X z₀)) w) + (β : ℝ) * Real.log (aux_sym_1914 (X z₀)) ≤
      Real.log (aux_sym_1914 V) := by
    have aux_sym_10106 : u z₀ = Real.log (aux_sym_1413 (mvpolyMatrixComplexDef_7 c (X z₀)) (η z₀)) + (β : ℝ) * Real.log (aux_sym_1914 (X z₀)) := rfl
    rw [aux_sym_10106, hqz] at hmax
    exact hmax
  have h_step_37292 : 0 < aux_sym_1914 V := aux_lt_lem_788 hV0
  have aux_sym_5406 : 0 < aux_sym_1914 (X z₀) ^ β := pow_pos (h_step_36865 z₀ hz₀) β
  rw [← Real.log_pow, ← Real.log_mul hpos.ne' aux_sym_5406.ne'] at h_step_5434
  have h7 := (Real.log_le_log_iff (mul_pos hpos aux_sym_5406) h_step_37292).1 h_step_5434
  linarith

end aux_sym_5167.AuxNs5459.MeasureMvpolyNs27
