import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs668MvpolyPoly1312
import Proofs.PolynomialRings.PolynomialRingsNs1820NormLe182
import Proofs.ConvexMeasure.ConvexMeasureNs2166ContEq50
import Proofs.ComplexAnalytic.ComplexAnalyticNs102MvpolyPolyCont
import Proofs.MatrixLinear.MatrixLinearNs1708NormEqMatrix
import Proofs.MatrixLinear.MatrixLinearNs378MatrixDetEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs594

open PolynomialRingsNs1856 PolynomialRingsNs668

variable {N R : ℕ}


private theorem norm_ne_zero_lem_18 {y : Space2 N} (hy : y ≠ 0) : matrixNormSumDef y ≠ 0 := by
  intro h
  apply hy
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using h'

private theorem norm_le_lem_182 (a : ℂ) (y : Space2 N) : matrixNormSumDef (a • y) = ‖a‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem norm_le_lem_1186 (y : Space2 N) : ‖y‖ ^ 2 ≤ matrixNormSumDef y := by
  have h0 : 0 ≤ matrixNormSumDef y := Finset.sum_nonneg fun _ _ => by positivity
  have : ‖y‖ ≤ Real.sqrt (matrixNormSumDef y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = matrixNormSumDef y := Real.sq_sqrt h0

private theorem norm_abs_eq_lem_8 {a : ℂ} (ha : a ≠ 0) (y : Space2 N) (l : Fin N) : mvpolyPolyDef_1312 (a • y) l = mvpolyPolyDef_1312 y l := by
  funext k
  simp only [mvpolyPolyDef_1312, Pi.smul_apply, smul_eq_mul, norm_le_lem_182, star_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rcases eq_or_ne (matrixNormSumDef y) 0 with h | h
  · simp [h]
  · have hn : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
    rw [hn]
    have ha' : star a ≠ 0 := star_ne_zero.2 ha
    field_simp

theorem norm_eq_of_mvpoly_poly_lem_8 {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (hσ : ∀ i l, (σ i l).IsHomogeneous e)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : Space2 N) :
    mvpolyPolyIdealDef σ c (a • y) = ‖a‖ ^ (2 * e) / ‖a‖ ^ 2 * mvpolyPolyIdealDef σ c y := by
  unfold mvpolyPolyIdealDef
  have core_arithmetic_eq_lem_15176 : ∀ l, (fun i => mvpolyPolyDef_1312 (a • y) l ⬝ᵥ fun k => MvPolynomial.eval (a • y) (σ i k)) =
      (a ^ e) • fun i => mvpolyPolyDef_1312 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k) := by
    intro l
    funext i
    rw [norm_abs_eq_lem_8 ha]
    have : (fun k => MvPolynomial.eval (a • y) (σ i k)) = (a ^ e) • fun k => MvPolynomial.eval y (σ i k) := by
      funext k
      rw [ComplexAnalyticNs102.matrix_linear_eq_lem_136 (hσ i k)]
      rfl
    rw [this, dotProduct_smul]
    rfl
  simp only [core_arithmetic_eq_lem_15176, MatrixLinearNs1708.norm_eq_of_matrix_lem_16, PolynomialRingsNs1820.polynomial_rings_eq_of_mvpoly_poly_lem_832 c ha, ← Finset.mul_sum, norm_le_lem_182, norm_pow]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [← pow_mul, mul_comm e 2]
  rcases eq_or_ne (matrixNormSumDef y) 0 with h | h
  · simp [h]
  · field_simp

private theorem convex_measure_prop_of_mvpoly_poly_lem_6 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space2 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (mvpolyPolyIdealDef σ c) y := by
  have h_step_hyp_41780 : ContDiffAt ℝ 2 (matrixNormSumDef : Space2 N → ℝ) y := MatrixLinearNs378.cont_eq_lem_50.contDiffAt
  have h_step_hyp_14782 : ContDiffAt ℝ 2 (fun x : Space2 N => ((matrixNormSumDef x : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y h_step_hyp_41780
  have h_step_hyp_40080 : ContDiffAt ℝ 2 (fun x : Space2 N => (((matrixNormSumDef x)⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (h_step_hyp_41780.inv (norm_ne_zero_lem_18 hy))
  have h_step_hyp_46074 : ∀ k, ContDiffAt ℝ 2 (fun x : Space2 N => x k) y := fun k => (contDiff_apply ℝ ℂ k).contDiffAt
  have hconj : ∀ k, ContDiffAt ℝ 2 (fun x : Space2 N => star (x k)) y := fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp y (h_step_hyp_46074 k)
  have artin_galois_le_lem_3434 : ∀ l k, ContDiffAt ℝ 2 (fun x : Space2 N => mvpolyPolyDef_1312 x l k) y := by
    intro l k
    have : (fun x : Space2 N => mvpolyPolyDef_1312 x l k) =
        fun x => (if l = k then 1 else 0) - x l * star (x k) * (((matrixNormSumDef x)⁻¹ : ℝ) : ℂ) := by
      funext x
      simp [mvpolyPolyDef_1312, div_eq_mul_inv]
    rw [this]
    exact contDiffAt_const.sub (((h_step_hyp_46074 l).mul (hconj k)).mul h_step_hyp_40080)
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, ContDiffAt ℝ 2 (fun x : Space2 N => MvPolynomial.eval x p) y :=
    fun p => ((ComplexAnalyticNs102.mvpoly_poly_eq_lem_776 p y).contDiffAt).restrict_scalars ℝ
  have h_eq_hyp_6184 : ContDiffAt ℝ 2 (fun x : Space2 N => fun i j => mvpolyPolyMatrixDef_26 c x i j) y :=
    ((PolynomialRingsNs1820.polynomial_rings_eq_of_mvpoly_poly_lem_250 c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hsum : ContDiffAt ℝ 2 (fun x : Space2 N =>
      ∑ l, convexMeasureDef_116 (mvpolyPolyMatrixDef_26 c x) fun i => mvpolyPolyDef_1312 x l ⬝ᵥ fun k => MvPolynomial.eval x (σ i k)) y := by
    refine ContDiffAt.sum fun l _ => ?_
    refine MatrixLinearNs378.matrix_linear_eq_of_matrix_lem_1338 (G := fun x i j => mvpolyPolyMatrixDef_26 c x i j) h_eq_hyp_6184 ?_
    refine contDiffAt_pi.2 fun i => ?_
    exact ContDiffAt.sum fun k _ => (artin_galois_le_lem_3434 l k).mul (heval _)
  exact hsum.div h_step_hyp_41780 (norm_ne_zero_lem_18 hy)

private def mvpolyPolyDef_1332 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (q : ℂ × Space2 N) : ℝ :=
  ‖q.1‖ ^ 2 * (matrixNormSumDef q.2 ^ β * mvpolyPolyIdealDef σ c q.2)

private theorem convex_measure_prop_of_mvpoly_poly_lem_12 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {q : ℂ × Space2 N} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (mvpolyPolyDef_1332 σ c β) q := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℂ × Space2 N => ‖q.1‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × Space2 N => matrixNormSumDef q.2 ^ β) q :=
    (MatrixLinearNs378.cont_eq_lem_50.contDiffAt.comp q contDiffAt_snd).pow β
  have h3 : ContDiffAt ℝ 2 (fun q : ℂ × Space2 N => mvpolyPolyIdealDef σ c q.2) q :=
    (convex_measure_prop_of_mvpoly_poly_lem_6 σ c hq).comp q contDiffAt_snd
  exact h1.mul (h2.mul h3)

private theorem norm_eq_of_mvpoly_poly_lem {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ) (y : Space2 N) :
    mvpolyPolyDef_1332 σ c (b + 1) (w, a • y) = (‖a‖ ^ 2) ^ (b + e) * mvpolyPolyDef_1332 σ c (b + 1) (w, y) := by
  simp only [mvpolyPolyDef_1332, norm_eq_of_mvpoly_poly_lem_8 hσ c ha, norm_le_lem_182]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

private theorem compact_abs_eq_lem_6 :
    IsCompact (closedBall (0 : ℂ) 1 ×ˢ {y : Space2 N | matrixNormSumDef y = 1}) := by
  refine (isCompact_closedBall 0 1).prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (MatrixLinearNs378.cont_eq_lem_50 (n := 0)).continuous continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Space2 N)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h := norm_le_lem_1186 y
    rw [show matrixNormSumDef y = 1 from hy] at h
    nlinarith [norm_nonneg y]

private theorem deriv_norm_exists_of_mvpoly_poly_lem (hL : IsMatrixExistsPred148) {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ) :
    ∃ K ≥ 0, ∀ (X : ℂ → Space2 N) (z : ℂ), AnalyticAt ℂ X z → X z ≠ 0 → matrixNormSumDef (X z) ≤ 1 → ‖z‖ ≤ 1 →
      derivDef_60 (fun t => ‖t‖ ^ 2 * (matrixNormSumDef (X t) ^ (b + 1) * mvpolyPolyIdealDef σ c (X t))) z 1 ≤
        K * (1 + matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) := by
  obtain ⟨K, hK0, hK⟩ := ConvexMeasureNs2166.norm_abs_exists_of_compact_lem (f := mvpolyPolyDef_1332 σ c (b + 1)) compact_abs_eq_lem_6
    fun q hq => convex_measure_prop_of_mvpoly_poly_lem_12 σ c (b + 1) fun h0 => by
      have h1 : matrixNormSumDef q.2 = 1 := hq.2
      rw [h0] at h1
      simp [matrixNormSumDef] at h1
  refine ⟨K, hK0, fun X z hX h_eq_hyp_8498 hX1 hz => ?_⟩
  set ν := matrixNormSumDef (X z) with hν
  have h_lt_hyp_468 : 0 < ν := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (norm_ne_zero_lem_18 h_eq_hyp_8498).symm
  have hq : 0 ≤ matrixNormSumDef (deriv X z) / ν := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) h_lt_hyp_468.le
  set a : ℂ := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) with ha
  have hnorm : ‖a‖ ^ 2 * ν = 1 := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h_lt_hyp_468.le, inv_mul_cancel₀ h_lt_hyp_468.ne']
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    simp at hnorm
  set Y : ℂ → ℂ × Space2 N := fun t => (t, a • X t) with hY
  have h_eq_hyp_9734 : (fun t => ‖t‖ ^ 2 * (matrixNormSumDef (X t) ^ (b + 1) * mvpolyPolyIdealDef σ c (X t))) =
      (fun x => ν ^ (b + e) * x) ∘ (mvpolyPolyDef_1332 σ c (b + 1) ∘ Y) := by
    funext t
    simp only [Function.comp, hY, norm_eq_of_mvpoly_poly_lem hσ c b ha0]
    rw [show ν ^ (b + e) * ((‖a‖ ^ 2) ^ (b + e) * mvpolyPolyDef_1332 σ c (b + 1) (t, X t)) =
        mvpolyPolyDef_1332 σ c (b + 1) (t, X t) by rw [← mul_assoc, ← mul_pow, mul_comm ν, hnorm, one_pow, one_mul]]
    simp only [mvpolyPolyDef_1332]
  have h_mem_hyp_928 : AnalyticAt ℂ Y z := analyticAt_id.prod ((analyticAt_const (v := a)).smul hX)
  have h_step_hyp_30768 : (Y z).2 ≠ 0 := smul_ne_zero ha0 h_eq_hyp_8498
  have h_step_hyp_58398 : ContDiffAt ℝ 2 (mvpolyPolyDef_1332 σ c (b + 1)) (Y z) := convex_measure_prop_of_mvpoly_poly_lem_12 σ c (b + 1) h_step_hyp_30768
  have hcomp : ContDiffAt ℝ 2 (mvpolyPolyDef_1332 σ c (b + 1) ∘ Y) z :=
    h_step_hyp_58398.comp z (h_mem_hyp_928.contDiffAt.restrict_scalars ℝ)
  have hχ : ContDiffAt ℝ 2 (fun x : ℝ => ν ^ (b + e) * x) ((mvpolyPolyDef_1332 σ c (b + 1) ∘ Y) z) :=
    contDiffAt_const.mul contDiffAt_id
  rw [h_eq_hyp_9734, hL.2.2.1 ℂ _ _ z 1 hcomp hχ, hL.2.1 ℂ (ℂ × Space2 N) _ Y z 1 h_step_hyp_58398 h_mem_hyp_928]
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
  have hmem : Y z ∈ closedBall (0 : ℂ) 1 ×ˢ {y : Space2 N | matrixNormSumDef y = 1} := by
    refine ⟨by simpa using hz, ?_⟩
    show matrixNormSumDef (a • X z) = 1
    rw [norm_le_lem_182, hnorm]
  have h_step_hyp_24042 := (abs_le.1 (hK (Y z) hmem (1, a • deriv X z))).2
  have core_arithmetic_eq_lem_15176 : ‖((1 : ℂ), a • deriv X z)‖ ^ 2 ≤ 1 + matrixNormSumDef (deriv X z) / ν := by
    rw [Prod.norm_def]
    have h1 : ‖a • deriv X z‖ ^ 2 ≤ matrixNormSumDef (deriv X z) / ν := by
      refine (norm_le_lem_1186 _).trans ?_
      have h2 : ‖a‖ ^ 2 * matrixNormSumDef (deriv X z) * ν = matrixNormSumDef (deriv X z) := by rw [mul_right_comm, hnorm, one_mul]
      rw [norm_le_lem_182, le_div_iff₀ h_lt_hyp_468, h2]
    rcases le_total ‖(1 : ℂ)‖ ‖a • deriv X z‖ with h | h
    · rw [max_eq_right h]
      linarith [hq]
    · rw [max_eq_left h]
      simp only [norm_one, one_pow]
      linarith [hq]
  have deriv_coeff_nat_deg_le_lem_6 : ν ^ (b + e) ≤ 1 := pow_le_one₀ h_lt_hyp_468.le hX1
  have h_le_hyp_12956 : 0 ≤ ν ^ (b + e) := by positivity
  have hR : 0 ≤ K * (1 + matrixNormSumDef (deriv X z) / ν) :=
    mul_nonneg hK0 (by linarith [hq])
  calc ν ^ (b + e) * derivDef_60 (mvpolyPolyDef_1332 σ c (b + 1)) (Y z) (1, a • deriv X z)
      ≤ ν ^ (b + e) * (K * (1 + matrixNormSumDef (deriv X z) / ν)) :=
        mul_le_mul_of_nonneg_left (h_step_hyp_24042.trans (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 hK0)) h_le_hyp_12956
    _ ≤ K * (1 + matrixNormSumDef (deriv X z) / ν) := by nlinarith

private theorem integrable_eq_lem_76 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => derivDef_60 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => derivDef_60 u x 1) z := by
    unfold derivDef_60
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem analytic_norm_ne_zero_of_mvpoly_poly_lem (hL : IsMatrixExistsPred148) {e : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {β : ℕ}
    (hβ : 1 ≤ β) : ∃ A, ∀ X : ℂ → Space2 N, AnalyticOnNhd ℂ X (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 ∧ matrixNormSumDef (X z) ≤ 1) →
        ∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => ‖t‖ ^ 2 * (matrixNormSumDef (X t) ^ β * mvpolyPolyIdealDef σ c (X t))) z 1 ≤
          A * (1 + derivIntegralDef X) := by
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := deriv_norm_exists_of_mvpoly_poly_lem hL hσ c b
  refine ⟨K * ((volume (ball (0 : ℂ) 1)).toReal + 1), fun X hX h_step_hyp_61424 => ?_⟩
  have h_step_hyp_2322 : Continuous (matrixNormSumDef : Space2 N → ℝ) := (MatrixLinearNs378.cont_eq_lem_50 (n := 0)).continuous
  have hfc : ContinuousOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z => matrixNormSumDef (deriv X z)) z := h_step_hyp_2322.continuousAt.comp (hX z hz).deriv.continuousAt
    have h2 : ContinuousAt (fun z => matrixNormSumDef (X z)) z := h_step_hyp_2322.continuousAt.comp (hX z hz).continuousAt
    exact (h1.div h2 (norm_ne_zero_lem_18 (h_step_hyp_61424 z hz).1)).continuousWithinAt
  have hfi : IntegrableOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (ball 0 1) :=
    (hfc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => ‖t‖ ^ 2 * (matrixNormSumDef (X t) ^ (b + 1) * mvpolyPolyIdealDef σ c (X t))) z := fun z hz =>
    (convex_measure_prop_of_mvpoly_poly_lem_12 σ c (b + 1) (h_step_hyp_61424 z hz).1).comp z
      ((analyticAt_id.prod (hX z hz)).contDiffAt.restrict_scalars ℝ)
  have h_integrable_hyp_120 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
  have hE : 0 ≤ derivIntegralDef X := setIntegral_nonneg measurableSet_ball fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hV : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  calc ∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => ‖t‖ ^ 2 * (matrixNormSumDef (X t) ^ (b + 1) * mvpolyPolyIdealDef σ c (X t))) z 1
      ≤ ∫ z in ball (0 : ℂ) 1, K * (1 + matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) := by
        refine setIntegral_mono_on (integrable_eq_lem_76 hG) ((h_integrable_hyp_120.add hfi).const_mul K) measurableSet_ball
          fun z hz => hK X z (hX z (ball_subset_closedBall hz)) (h_step_hyp_61424 z (ball_subset_closedBall hz)).1
            (h_step_hyp_61424 z (ball_subset_closedBall hz)).2 ?_
        simpa using (mem_ball_zero_iff.1 hz).le
    _ = K * ((volume (ball (0 : ℂ) 1)).toReal + derivIntegralDef X) := by
        rw [integral_const_mul, integral_add h_integrable_hyp_120 hfi]
        simp [derivIntegralDef, Measure.real]
    _ ≤ K * ((volume (ball (0 : ℂ) 1)).toReal + 1) * (1 + derivIntegralDef X) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs594
