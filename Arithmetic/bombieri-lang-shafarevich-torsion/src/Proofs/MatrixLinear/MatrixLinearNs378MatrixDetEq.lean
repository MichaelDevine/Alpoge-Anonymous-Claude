import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.MatrixLinearNs378

theorem matrix_det_eq_lem_242 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {c : E → Fin k → Fin k → ℂ} {U : Set E} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun y => (Matrix.of (c y)).det) U := by
  have he : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) U := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def]
  exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ => he (σ i) i).const_smul _

theorem matrix_eq_of_det_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {c : E → Fin k → Fin k → ℂ} {U : Set E} (hc : ContDiffOn ℝ ∞ c U)
    (diff_det_eq_of_matrix_lem_6 : ∀ y ∈ U, (Matrix.of (c y)).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun y i j => (Matrix.of (c y))⁻¹ i j : E → Fin k → Fin k → ℂ) U := by
  have he : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) U := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((matrix_det_eq_lem_242 hc).inv diff_det_eq_of_matrix_lem_6).mul ?_
  have hu : ContDiffOn ℝ ∞ (fun y a b => (Matrix.of (c y)).updateRow j (Pi.single i 1) a b :
      E → Fin k → Fin k → ℂ) U := by
    refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    by_cases hab : a = j
    · subst hab
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hab, Matrix.of_apply]
      exact he a b
  exact matrix_det_eq_lem_242 hu

theorem matrix_linear_eventually_of_cont_matrix_lem {E : Type} [TopologicalSpace E] {k : ℕ} {c : E → Fin k → Fin k → ℂ} {y₀ : E}
    (hc : ContinuousAt c y₀) (core_arithmetic_eq_lem_19180 : ∀ y, (Matrix.of (c y)).IsHermitian) (h : (Matrix.of (c y₀)).PosDef) :
    ∀ᶠ y in 𝓝 y₀, (Matrix.of (c y)).PosDef := by
  have hF : Continuous fun p : (Fin k → Fin k → ℂ) × Space2 k =>
      (star p.2 ⬝ᵥ (Matrix.of p.1) *ᵥ p.2).re := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
    fun_prop
  have hK : IsCompact (sphere (0 : Space2 k) 1) := isCompact_sphere 0 1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ sphere (0 : Space2 k) 1,
      0 < (star v ⬝ᵥ (Matrix.of (c y)) *ᵥ v).re := by
    refine hK.eventually_forall_of_forall_eventually fun v core_arithmetic_eq_lem_15176 => ?_
    have abs_sum_le_lem_246 : v ≠ 0 := by
      intro abs_sum_le_lem_246
      simp [abs_sum_le_lem_246] at core_arithmetic_eq_lem_15176
    have hpos : 0 < (star v ⬝ᵥ (Matrix.of (c y₀)) *ᵥ v).re :=
      (Complex.pos_iff.1 (h.dotProduct_mulVec_pos abs_sum_le_lem_246)).1
    have hcont : ContinuousAt (fun p : E × Space2 k => (star p.2 ⬝ᵥ (Matrix.of (c p.1)) *ᵥ p.2).re)
        (y₀, v) :=
      hF.continuousAt.comp (f := fun p : E × Space2 k => (c p.1, p.2))
        ((hc.comp continuousAt_fst).prodMk continuousAt_snd)
    exact hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with y hy
  refine PosDef.of_dotProduct_mulVec_pos (core_arithmetic_eq_lem_19180 y) fun x hx => ?_
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : Space2 k := ((‖x‖ : ℂ)⁻¹) • x with h_step_hyp_27284
  have hu : u ∈ sphere (0 : Space2 k) 1 := by
    rw [mem_sphere_zero_iff_norm, h_step_hyp_27284, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnx, inv_mul_cancel₀ hnx.ne']
  have hxu : x = (‖x‖ : ℂ) • u := by
    rw [h_step_hyp_27284, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hnx.ne'), one_smul]
  have core_arithmetic_eq_of_has_deriv_lem_2 := hy u hu
  have core_arithmetic_eq_of_has_deriv_lem : (star u ⬝ᵥ (Matrix.of (c y)) *ᵥ u).im = 0 :=
    (core_arithmetic_eq_lem_19180 y).im_star_dotProduct_mulVec_self u
  have heq : star x ⬝ᵥ (Matrix.of (c y)) *ᵥ x =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (Matrix.of (c y)) *ᵥ u) := by
    conv_lhs => rw [hxu]
    rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [heq, Complex.pos_iff]
  constructor
  · rw [Complex.re_ofReal_mul]
    positivity
  · rw [Complex.im_ofReal_mul, core_arithmetic_eq_of_has_deriv_lem, mul_zero]

theorem matrix_linear_eq_of_matrix_lem_1338 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {G : E → Fin k → Fin k → ℂ} {η : E → Space2 k} {z : E} {n : WithTop ℕ∞} (hG : ContDiffAt ℝ n G z)
    (hη : ContDiffAt ℝ n η z) : ContDiffAt ℝ n (fun t => convexMeasureDef_116 (Matrix.of (G t)) (η t)) z := by
  have h_step_hyp_26470 : ∀ i j, ContDiffAt ℝ n (fun t => G t i j) z := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hG i) j
  have h_step_hyp_21680 : ∀ i, ContDiffAt ℝ n (fun t => η t i) z := fun i => contDiffAt_pi.1 hη i
  have hs : ∀ i, ContDiffAt ℝ n (fun t => star (η t i)) z := fun i =>
    Complex.conjCLE.contDiff.contDiffAt.comp z (h_step_hyp_21680 i)
  simp only [convexMeasureDef_116, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  refine Complex.reCLM.contDiff.contDiffAt.comp z ?_
  exact ContDiffAt.sum fun i _ => (hs i).mul (ContDiffAt.sum fun j _ => (h_step_hyp_26470 i j).mul (h_step_hyp_21680 j))

theorem cont_eq_lem_50 {k : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (matrixNormSumDef : Space2 k → ℝ) := by
  show ContDiff ℝ n (fun v : Space2 k => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

end Arithmetic2.Hyperbolic.MatrixLinearNs378
