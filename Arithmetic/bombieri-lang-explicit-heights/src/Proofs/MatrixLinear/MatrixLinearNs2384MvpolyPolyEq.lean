import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs668MvpolyPoly1312
import Proofs.ConvexMeasure.ConvexMeasureNs1722ConvexMeasureEq
import Proofs.PolynomialRings.PolynomialRingsNs1820NormLe182
import Proofs.MatrixLinear.MatrixLinearNs1000DerivLogExists

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs2384

open PolynomialRingsNs1856 PolynomialRingsNs668

variable {N n R : ℕ}


private theorem mvpoly_poly_eq_lem_776 {ι : Type} [Fintype ι] {g : ℂ → ι → ℂ} {t : ℂ} (hg : AnalyticAt ℂ g t)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (g s) p) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hg i)

private theorem det_eq_of_matrix_lem_162 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) : AnalyticAt ℂ (fun s => (M s).det) t := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

private theorem matrix_linear_eq_of_matrix_det_lem_84 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {t : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun s => M s i j) t) (hd : (M t).det ≠ 0) (i j : Fin k) :
    AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((det_eq_of_matrix_lem_162 h).inv hd).mul (det_eq_of_matrix_lem_162 fun a b => ?_)
  by_cases hab : a = j
  · simp only [hab, Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hab]
    exact h a b

private theorem cont_eq_lem_50 {k : ℕ} {m : WithTop ℕ∞} : ContDiff ℝ m (matrixNormSumDef : Space2 k → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem tensor_liouville_lt_lem_26 {k : ℕ} {v : Space2 k} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < matrixNormSumDef v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
  have : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ i))

private theorem matrix_linear_eq_of_matrix_lem_496 {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℂ) (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Space2 k) : convexMeasureDef_116 (S.conjTranspose * M * S) x = convexMeasureDef_116 M (S.mulVec x) := by
  unfold convexMeasureDef_116
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem matrix_linear_eq_of_matrix_lem_1074 {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) (x : Space2 k) :
    convexMeasureDef_116 (U.conjTranspose * U) x = matrixNormSumDef (U.mulVec x) := by
  have h := matrix_linear_eq_of_matrix_lem_496 U 1 x
  rw [Matrix.mul_one] at h
  rw [h]
  unfold convexMeasureDef_116 matrixNormSumDef
  simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
  norm_cast

private theorem matrix_linear_lt_of_matrix_lem_14 {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : M.PosDef) {x : Space2 k} (hx : x ≠ 0) :
    0 < convexMeasureDef_116 M x :=
  (Complex.pos_iff.1 (hM.dotProduct_mulVec_pos hx)).1

private theorem matrix_linear_eq_lem_13148 {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    derivDef_60 (fun x => u x + w x) z 1 = derivDef_60 u z 1 + derivDef_60 w z 1 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 z] fderiv ℝ u + fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_step_hyp_61118 hwx
    exact fderiv_add (h_step_hyp_61118.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_deg_hyp_22 : DifferentiableAt ℝ (fderiv ℝ w) z := (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold derivDef_60
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, fderiv_add hdu h_deg_hyp_22]
  simp only [add_apply]
  ring

private theorem matrix_linear_eq_lem_3230 (a : ℝ) {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    derivDef_60 (fun x => a * u x) z 1 = a * derivDef_60 u z 1 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (fun x => a * u x) =ᶠ[𝓝 z] a • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with x h_step_hyp_61118
    exact fderiv_const_mul (h_step_hyp_61118.differentiableAt (by norm_num)) a
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold derivDef_60
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, fderiv_const_smul hdu]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem matrix_linear_eq_of_matrix_lem_1338 {k : ℕ} {M : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → Space2 k} {t : ℂ}
    {m : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ m (fun s => M s i j) t) (core_arithmetic_eq_lem_15176 : ∀ i, ContDiffAt ℝ m (fun s => v s i) t) :
    ContDiffAt ℝ m (fun s => convexMeasureDef_116 (M s) (v s)) t := by
  have h : ContDiffAt ℝ m (fun s => ∑ i, star (v s i) * ∑ j, M s i j * v s j) t :=
    ContDiffAt.sum fun i _ => ((Complex.conjCLE.contDiff.contDiffAt).comp t (core_arithmetic_eq_lem_15176 i)).mul
      (ContDiffAt.sum fun j _ => (hM i j).mul (core_arithmetic_eq_lem_15176 j))
  exact Complex.reCLM.contDiff.contDiffAt.comp t h

theorem deriv_log_ne_zero_of_mvpoly_poly_lem (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) (h_finrank_hyp_62 : IsCompactMatrixDerivExistsPred) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.IsMvpolyPolyPropPred76 δ φ e σ c) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → Space2 N) (η : ℂ → Space2 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.matrix_linear_nonempty_lem_12 →
        -(β : ℝ) * matrixNormDef (X z) (deriv X z) ≤ derivDef_60 (fun t => Real.log (convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X t)) (η t))) z 1 := by
  obtain ⟨b, polynomial_rings_eq_lem_496, hb⟩ := MatrixLinearNs1000.deriv_log_exists_of_mvpoly_poly_lem h_step_hyp_47220 h_finrank_hyp_62 hc
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη h_lt_hyp_1032 h_eq_hyp_8498 => le_trans ?_ (hb X η z hX hη h_lt_hyp_1032 h_eq_hyp_8498)⟩
  have hf : 0 ≤ matrixNormDef (X z) (deriv X z) := (((h_eq_hyp_4872 N 0).2 (X z) h_eq_hyp_8498.1).2 (deriv X z)).2.1
  have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
  nlinarith

theorem matrix_linear_prop_of_mvpoly_poly_lem_486 (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) (h_eq_hyp_4872 : CoreArithmeticStruct482) {C : Cone N n}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} {β : ℕ}
    (hβ : ∀ (X : ℂ → Space2 N) (η : ℂ → Space2 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.matrix_linear_nonempty_lem_12 →
        -(β : ℝ) * matrixNormDef (X z) (deriv X z) ≤ derivDef_60 (fun t => Real.log (convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X t)) (η t))) z 1)
    {T : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N}
    (hX : C.IsMatrixLinearEqPred736 T X B L) (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1)
    (hpd : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (mvpolyPolyDef_576 σ c L X z)).PosDef)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1))
    (diff_det_eq_of_matrix_lem_6 : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (h_mem_hyp_4184 : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (mvpolyPolyDef_576 σ c L X z)) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      matrixNormSumDef (X z) ^ β * convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 σ c L X z)) w ≤ matrixNormSumDef ((Matrix.of (U z)).mulVec w) := by
  intro z₀ hz₀ w
  by_cases hw : w = 0
  · subst hw
    simp [convexMeasureDef_116, matrixNormSumDef]
  have hunit : ∀ t ∈ closedBall (0 : ℂ) 1, IsUnit (Matrix.of (U t)).det := fun t ht =>
    isUnit_iff_ne_zero.2 (diff_det_eq_of_matrix_lem_6 t ht)
  set V : Space2 n := (Matrix.of (U z₀)).mulVec w with hV
  have hV0 : V ≠ 0 := by
    intro h0
    apply hw
    have h1 := congrArg (fun v => ((Matrix.of (U z₀))⁻¹).mulVec v) h0
    simpa [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀)] using h1
  set η : ℂ → Space2 R := fun t => (combinatorics_graph_eq_of_finrank_lem σ L X t).mulVec (((Matrix.of (U t))⁻¹).mulVec V) with hη
  have h_mem_hyp_2430 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ∈ C.matrix_linear_nonempty_lem_12 := fun t ht => (hX.1 t ht).1.1
  have h_mem_hyp_3608 : ∀ t ∈ closedBall (0 : ℂ) 1, X t ≠ 0 := fun t ht => (h_mem_hyp_2430 t ht).1
  have h_step_hyp_41780 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < matrixNormSumDef (X t) := fun t ht => tensor_liouville_lt_lem_26 (h_mem_hyp_3608 t ht)
  have h_mem_hyp_2980 : ∀ t ∈ closedBall (0 : ℂ) 1, ((Matrix.of (U t))⁻¹).mulVec V ≠ 0 := by
    intro t ht h0
    apply hV0
    have h1 := congrArg (fun v => (Matrix.of (U t)).mulVec v) h0
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht)] using h1
  have hq : ∀ t, convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X t)) (η t) =
      convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 σ c L X t)) (((Matrix.of (U t))⁻¹).mulVec V) := fun t =>
    (matrix_linear_eq_of_matrix_lem_496 _ _ _).symm
  have h_mem_hyp_2086 : ∀ t ∈ closedBall (0 : ℂ) 1, 0 < convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X t)) (η t) := fun t ht => by
    rw [hq]
    exact matrix_linear_lt_of_matrix_lem_14 (hpd t ht) (h_mem_hyp_2980 t ht)
  have h_mem_hyp_2868 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X t := fun t ht => hX.2.1.1 t ht
  have h_mem_hyp_2302 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L t := fun t ht => hX.2.2.2.1 t ht
  have h_mem_hyp_2146 : ∀ t ∈ closedBall (0 : ℂ) 1, ∀ i j, AnalyticAt ℂ (fun s => Matrix.of (U s) i j) t := fun t ht i j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hU t ht) i) j
  have h_mem_hyp_2544 : ∀ t ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ η t := by
    intro t ht
    refine analyticAt_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct, combinatorics_graph_eq_of_finrank_lem, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.mul ?_
      (Finset.analyticAt_fun_sum _ fun b _ => (matrix_linear_eq_of_matrix_det_lem_84 (h_mem_hyp_2146 t ht) (diff_det_eq_of_matrix_lem_6 t ht) a b).mul analyticAt_const)
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (h_mem_hyp_2302 t ht) a.succ) k).mul (mvpoly_poly_eq_lem_776 (h_mem_hyp_2868 t ht) _)
  have hXC : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ ∞ X t := fun t ht =>
    (h_mem_hyp_2868 t ht).contDiffAt.restrict_scalars ℝ
  have h_ne_zero_hyp_136 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X s)) (η s)) t := by
    intro t ht
    have h_eq_hyp_6184 : ContDiffAt ℝ ∞ (fun s => fun i j => mvpolyPolyMatrixDef_26 c (X s) i j) t :=
      ((PolynomialRingsNs1820.polynomial_rings_eq_of_mvpoly_poly_lem_250 c).contDiffAt (isOpen_compl_singleton.mem_nhds (h_mem_hyp_3608 t ht))).comp t (hXC t ht)
    refine (matrix_linear_eq_of_matrix_lem_1338 (M := fun s => mvpolyPolyMatrixDef_26 c (X s)) (fun i j => contDiffAt_pi.1 (contDiffAt_pi.1 h_eq_hyp_6184 i) j)
      fun i => contDiffAt_pi.1 ((h_mem_hyp_2544 t ht).contDiffAt.restrict_scalars ℝ) i).of_le ?_
    norm_num
  have prop_fld_2238 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun s => matrixNormSumDef (X s)) t := fun t ht =>
    cont_eq_lem_50.contDiffAt.comp t ((hXC t ht).of_le (by norm_num))
  set u : ℂ → ℝ := fun s => Real.log (convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X s)) (η s)) + (β : ℝ) * Real.log (matrixNormSumDef (X s)) with hu
  have h_mem_hyp_2970 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u t := fun t ht =>
    ((h_ne_zero_hyp_136 t ht).log (h_mem_hyp_2086 t ht).ne').add (contDiffAt_const.mul ((prop_fld_2238 t ht).log (h_step_hyp_41780 t ht).ne'))
  have h_le_hyp_790 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ derivDef_60 u t 1 := by
    intro t ht
    have ht' := ball_subset_closedBall ht
    have h1 := (h_ne_zero_hyp_136 t ht').log (h_mem_hyp_2086 t ht').ne'
    have h2 := (prop_fld_2238 t ht').log (h_step_hyp_41780 t ht').ne'
    rw [hu, matrix_linear_eq_lem_13148 h1 (contDiffAt_const.mul h2), matrix_linear_eq_lem_3230 _ h2]
    have diff_on_diff_exists_lem_8 : derivDef_60 (fun s => Real.log (matrixNormSumDef (X s))) t 1 = matrixNormDef (X t) (deriv X t) := by
      have hf : ContDiffAt ℝ 2 (fun y : Space2 N => Real.log (matrixNormSumDef y)) (X t) :=
        cont_eq_lem_50.contDiffAt.log (h_step_hyp_41780 t ht').ne'
      have h3 := hL.2.1 ℂ (Space2 N) (fun y => Real.log (matrixNormSumDef y)) X t 1 hf (h_mem_hyp_2868 t ht')
      rw [show (fun s => Real.log (matrixNormSumDef (X s))) = (fun y : Space2 N => Real.log (matrixNormSumDef y)) ∘ X from rfl, h3]
      exact (((h_eq_hyp_4872 N 0).2 (X t) (h_mem_hyp_3608 t ht')).2 (deriv X t)).1
    rw [diff_on_diff_exists_lem_8]
    have h_lt_hyp_1032 : η t ≠ 0 := by
      intro h0
      have h4 := h_mem_hyp_2086 t ht'
      rw [h0] at h4
      simp [convexMeasureDef_116] at h4
    have h5 := hβ X η t (h_mem_hyp_2868 t ht') (h_mem_hyp_2544 t ht') h_lt_hyp_1032 (h_mem_hyp_2430 t ht')
    linarith
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ t ∈ sphere (0 : ℂ) 1, u t ≤ Real.log (matrixNormSumDef V) := by
    intro t ht
    have ht' := sphere_subset_closedBall ht
    simp only [hu]
    rw [hq, ← h_mem_hyp_4184 t ht, matrix_linear_eq_of_matrix_lem_1074, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hunit t ht'),
      Matrix.one_mulVec, hX1 t ht, Real.log_one, mul_zero, add_zero]
  have hmax := ConvexMeasureNs1722.convex_measure_le_lem_2356 hL hG h_mem_hyp_2970 h_le_hyp_790 supp_coeff_le_of_mvpoly_poly_lem_80 z₀ hz₀
  have hw' : ((Matrix.of (U z₀))⁻¹).mulVec V = w := by
    rw [hV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hunit z₀ hz₀), Matrix.one_mulVec]
  have hqz := hq z₀
  rw [hw'] at hqz
  have hpos := h_mem_hyp_2086 z₀ hz₀
  rw [hqz] at hpos
  have h_log_hyp_54 : Real.log (convexMeasureDef_116 (Matrix.of (mvpolyPolyDef_576 σ c L X z₀)) w) + (β : ℝ) * Real.log (matrixNormSumDef (X z₀)) ≤
      Real.log (matrixNormSumDef V) := by
    have core_arithmetic_eq_lem_23628 : u z₀ = Real.log (convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c (X z₀)) (η z₀)) + (β : ℝ) * Real.log (matrixNormSumDef (X z₀)) := rfl
    rw [core_arithmetic_eq_lem_23628, hqz] at hmax
    exact hmax
  have h_lt_hyp_1538 : 0 < matrixNormSumDef V := tensor_liouville_lt_lem_26 hV0
  have deriv_coeff_nat_deg_le_lem_6 : 0 < matrixNormSumDef (X z₀) ^ β := pow_pos (h_step_hyp_41780 z₀ hz₀) β
  rw [← Real.log_pow, ← Real.log_mul hpos.ne' deriv_coeff_nat_deg_le_lem_6.ne'] at h_log_hyp_54
  have h7 := (Real.log_le_log_iff (mul_pos hpos deriv_coeff_nat_deg_le_lem_6) h_lt_hyp_1538).1 h_log_hyp_54
  linarith

end Arithmetic2.Hyperbolic.MatrixLinearNs2384
