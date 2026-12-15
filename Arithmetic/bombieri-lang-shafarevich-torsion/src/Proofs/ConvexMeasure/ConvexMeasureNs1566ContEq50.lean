import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1960CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq
import Proofs.PolynomialRings.PolynomialRingsNs668MvpolyPoly1312
import Proofs.PolynomialRings.PolynomialRingsNs1820NormLe182
import Proofs.ConvexMeasure.ConvexMeasureNs1376Cont62

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1566

open Arithmetic2.Hyperbolic.PolynomialRingsNs1856 Arithmetic2.Hyperbolic.PolynomialRingsNs668 Arithmetic2.Hyperbolic.PolynomialRingsNs1820 PolynomialRingsNs1960

variable {N n R : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cont_eq_lem_50 {k : ℕ} : ContDiff ℝ 2 (matrixNormSumDef : Space2 k → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem convex_measure_eq_lem_1744 {f : E → ℂ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (fun y => star (f y)) x :=
  conjCLE.contDiff.contDiffAt.comp x hf

private theorem mvpoly_poly_eq_lem_1218 {m : ℕ} (p : MvPolynomial (Fin m) ℂ) {f : E → Fin m → ℂ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 2 (fun y => MvPolynomial.eval (f y) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiffAt_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiffAt_pi.1 hf i)

private theorem convex_measure_eq_lem_2284 {k : ℕ} {f g : E → Space2 k} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 2 (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 hf i).mul (contDiffAt_pi.1 hg i)

private theorem matrix_linear_eq_of_matrix_lem_1338 {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℂ} {v : E → Space2 k} {x : E}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y => M y i j) x) (core_arithmetic_eq_lem_15176 : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 2 (fun y => convexMeasureDef_116 (M y) (v y)) x := by
  unfold convexMeasureDef_116
  have hs : ContDiffAt ℝ 2 (fun y => star (v y)) x := contDiffAt_pi.2 fun i => convex_measure_eq_lem_1744 (contDiffAt_pi.1 core_arithmetic_eq_lem_15176 i)
  have hm : ContDiffAt ℝ 2 (fun y => (M y).mulVec (v y)) x := by
    refine contDiffAt_pi.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (hM i j).mul (contDiffAt_pi.1 core_arithmetic_eq_lem_15176 j)
  exact reCLM.contDiff.contDiffAt.comp x (convex_measure_eq_lem_2284 hs hm)

private theorem convex_measure_prop_of_mvpoly_poly_lem_6 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : Space2 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (mvpolyPolyIdealDef σ c) y := by
  have hc : ContDiffAt ℝ 2 (fun y : Space2 N => fun i j => mvpolyPolyMatrixDef_26 c y i j) y :=
    ((polynomial_rings_eq_of_mvpoly_poly_lem_250 c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have h_ne_zero_hyp_1004 : ∀ i j, ContDiffAt ℝ 2 (fun y => mvpolyPolyMatrixDef_26 c y i j) y := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hc i) j
  have hn : ContDiffAt ℝ 2 (fun y : Space2 N => (matrixNormSumDef y : ℂ)) y := ofRealCLM.contDiff.contDiffAt.comp y cont_eq_lem_50.contDiffAt
  have h_step_hyp_27034 : ∀ l, ContDiffAt ℝ 2 (fun y : Space2 N => mvpolyPolyDef_1312 y l) y := by
    intro l
    unfold mvpolyPolyDef_1312
    refine contDiffAt_pi.2 fun k => contDiffAt_const.sub ?_
    simp only [div_eq_mul_inv]
    refine (((contDiff_apply ℝ ℂ l).contDiffAt).mul (convex_measure_eq_lem_1744 (contDiff_apply ℝ ℂ k).contDiffAt)).mul (hn.inv ?_)
    exact_mod_cast (tensor_liouville_lt_lem_26 hy).ne'
  unfold mvpolyPolyIdealDef
  refine ContDiffAt.div (ContDiffAt.sum fun l _ => matrix_linear_eq_of_matrix_lem_1338 h_ne_zero_hyp_1004 ?_) cont_eq_lem_50.contDiffAt (tensor_liouville_lt_lem_26 hy).ne'
  exact contDiffAt_pi.2 fun i => convex_measure_eq_lem_2284 (h_step_hyp_27034 l)
    (contDiffAt_pi.2 fun k => mvpoly_poly_eq_lem_1218 _ contDiffAt_id)

private theorem convex_measure_eq_lem_2602 {f g : E → Space2 N} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (coeff_ne_zero_of_val_lem : f x ≠ 0) : ContDiffAt ℝ 2 (fun y => matrixNormDef (f y) (g y)) x := by
  unfold matrixNormDef
  have hs : ContDiffAt ℝ 2 (fun y => star (f y)) x := contDiffAt_pi.2 fun i => convex_measure_eq_lem_1744 (contDiffAt_pi.1 hf i)
  exact ContDiffAt.div (((cont_eq_lem_50.contDiffAt.comp x hf).mul (cont_eq_lem_50.contDiffAt.comp x hg)).sub
      ((contDiff_norm_sq ℝ).contDiffAt.comp x (convex_measure_eq_lem_2284 hs hg)))
    ((cont_eq_lem_50.contDiffAt.comp x hf).pow 2) (pow_ne_zero 2 (tensor_liouville_lt_lem_26 coeff_ne_zero_of_val_lem).ne')

private theorem polynomial_rings_eq_lem_1604 (y V : Space2 N) (a : ℂ) : matrixNormDef y (a • V) = ‖a‖ ^ 2 * matrixNormDef y V := by
  unfold matrixNormDef matrixNormSumDef
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, dotProduct_smul, ← Finset.mul_sum]
  ring

private theorem sum_mem_lem_394 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) z) : derivDef_60 (fun t => ∑ i ∈ s, f i t) z 1 = ∑ i ∈ s, derivDef_60 (f i) z 1 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (fun t => ∑ i ∈ s, f i t) =ᶠ[𝓝 z] fun t => ∑ i ∈ s, fderiv ℝ (f i) t := by
    have h : ∀ᶠ t in 𝓝 z, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) t :=
      (eventually_all_finset s).2 fun i hi => (hf i hi).eventually (by simp)
    filter_upwards [h] with t ht
    exact fderiv_fun_sum fun i hi => (ht i hi).differentiableAt (by norm_num)
  have hd : ∀ i ∈ s, DifferentiableAt ℝ (fderiv ℝ (f i)) z := fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold derivDef_60
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, fderiv_fun_sum hd]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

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

theorem convex_measure_prop_of_mvpoly_poly_lem (hG : IsLogNormIntegralMemPred) {C : Pair N n} {T : ℝ}
    (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ)
    {X : ℂ → Space2 N} {c : ℂ → Fin n → Space2 C.R} {L : ℂ → Fin (n + 1) → Space2 C.P} (hX : C.IsMatrixLinearMemPred36 T X c L)
    {U : ℂ → Fin n → Fin n → ℂ} (hU : AnalyticOnNhd ℂ U (closedBall 0 1)) {β : ℕ}
    (core_arithmetic_prop_lem_2620 : ∀ z ∈ ball (0 : ℂ) 1,
      matrixNormSumDef (X z) ^ β * mvpolyPolyIdealDef C.field h (X z) ≤ ∑ j, matrixNormDef (X z) (schemes_curves_prop_lem_8 C.field (X z) (finrankSubmoduleSubmoduleDef U c z j)))
    (hon : ∀ z ∈ sphere (0 : ℂ) 1,
      matrixNormSumDef (X z) ^ β * mvpolyPolyIdealDef C.field h (X z) = ∑ j, matrixNormDef (X z) (schemes_curves_prop_lem_8 C.field (X z) (finrankSubmoduleSubmoduleDef U c z j))) :
    ∑ j, ∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => matrixNormDef (X t) (t • schemes_curves_prop_lem_8 C.field (X t) (finrankSubmoduleSubmoduleDef U c t j))) z 1 ≤
      ∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => ‖t‖ ^ 2 * (matrixNormSumDef (X t) ^ β * mvpolyPolyIdealDef C.field h (X t))) z 1 := by
  have h_mem_hyp_3608 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1 z hz).1.1
  have h_mem_hyp_2866 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 X z := fun z hz =>
    ((hX.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have hcd : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 c z := fun z hz =>
    ((hX.2.2.1.1 z hz).contDiffAt).restrict_scalars ℝ
  have prop_fld_1338 : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 U z := fun z hz => ((hU z hz).contDiffAt).restrict_scalars ℝ
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => t • schemes_curves_prop_lem_8 C.field (X t) (finrankSubmoduleSubmoduleDef U c t j)) z := by
    intro j z hz
    refine contDiffAt_id.smul ?_
    unfold schemes_curves_prop_lem_8 finrankSubmoduleSubmoduleDef
    refine contDiffAt_pi.2 fun l => ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.mul ?_ (mvpoly_poly_eq_lem_1218 _ (h_mem_hyp_2866 z hz))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ContDiffAt.sum fun a _ =>
      (contDiffAt_pi.1 (contDiffAt_pi.1 (prop_fld_1338 z hz) j) a).mul (contDiffAt_pi.1 (contDiffAt_pi.1 (hcd z hz) a) i)
  have hF : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => matrixNormDef (X t) (t • schemes_curves_prop_lem_8 C.field (X t) (finrankSubmoduleSubmoduleDef U c t j))) z :=
    fun j z hz => convex_measure_eq_lem_2602 (h_mem_hyp_2866 z hz) (supp_coeff_le_of_mvpoly_poly_lem_80 j z hz) (h_mem_hyp_3608 z hz)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1,
      derivDef_60 (fun t => ∑ j, matrixNormDef (X t) (t • schemes_curves_prop_lem_8 C.field (X t) (finrankSubmoduleSubmoduleDef U c t j))) z 1 =
        ∑ j, derivDef_60 (fun t => matrixNormDef (X t) (t • schemes_curves_prop_lem_8 C.field (X t) (finrankSubmoduleSubmoduleDef U c t j))) z 1 := fun z hz =>
    sum_mem_lem_394 Finset.univ fun j _ => hF j z (ball_subset_closedBall hz)
  rw [← integral_finsetSum _ fun j _ => integrable_eq_lem_76 (hF j),
    ← setIntegral_congr_fun measurableSet_ball hsum]
  refine ConvexMeasureNs1376.integral_le_lem_156 hG (fun z hz => ContDiffAt.sum fun j _ => hF j z hz) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_)
  · exact (contDiff_norm_sq ℝ).contDiffAt.mul (((cont_eq_lem_50.contDiffAt.comp z (h_mem_hyp_2866 z hz)).pow β).mul
      ((convex_measure_prop_of_mvpoly_poly_lem_6 C.field h (h_mem_hyp_3608 z hz)).comp z (h_mem_hyp_2866 z hz)))
  · simp only [polynomial_rings_eq_lem_1604, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_prop_lem_2620 z hz) (sq_nonneg _)
  · simp only [polynomial_rings_eq_lem_1604, ← hon z hz, mem_sphere_zero_iff_norm.1 hz, one_pow, one_mul]

end Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1566
