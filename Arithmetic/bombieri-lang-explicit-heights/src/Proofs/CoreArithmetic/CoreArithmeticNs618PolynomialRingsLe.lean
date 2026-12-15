import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.CoreArithmeticNs1518.CoreArithmeticNs618

open Arithmetic2.Hyperbolic

variable {n : ℕ}

theorem polynomial_rings_le_lem_1180 (v : Space2 n) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem core_arithmetic_eq_lem_21548 (c : ℝ) (w : Space2 n) : matrixNormSumDef (fun j => (c : ℂ) * w j) = c ^ 2 * matrixNormSumDef w := by
  unfold matrixNormSumDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem cont_eq_lem_50 : ContDiff ℝ ∞ (matrixNormSumDef : Space2 n → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem matrix_linear_eq_lem_13148 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    derivDef_60 (fun z => f z + g z) y v = derivDef_60 f y v + derivDef_60 g y v := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_ne_zero_hyp_186
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_ne_zero_hyp_186.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold derivDef_60
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem core_arithmetic_eq_of_diff_has_deriv_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    derivDef_8 (fun z => (χ (f z) : ℂ)) y v = c * derivDef_8 (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold derivDef_8
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem cont_eq_lem_106 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {f : Space2 n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => matrixNormSumDef fun j => derivDef_8 f y (convexMeasureDef_898 j)) Ω ∧
      ContinuousOn (fun y => matrixNormSumDef fun j => derivDef_32 f y (convexMeasureDef_898 j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen h_step_hyp_61992 (by simp)
  have core_arithmetic_eq_lem_15176 : ∀ w : Space2 n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold matrixNormSumDef derivDef_8 derivDef_32
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((core_arithmetic_eq_lem_15176 _).sub (continuousOn_const.mul (core_arithmetic_eq_lem_15176 _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((core_arithmetic_eq_lem_15176 _).add (continuousOn_const.mul (core_arithmetic_eq_lem_15176 _))).div_const 2).norm).pow 2

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.CoreArithmeticNs1518.CoreArithmeticNs618
