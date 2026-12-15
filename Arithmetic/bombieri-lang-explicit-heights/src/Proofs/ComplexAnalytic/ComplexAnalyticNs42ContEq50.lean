import Proofs.ConvexMeasure.ConvexMeasureNs596DiffEventually

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ComplexAnalyticNs42

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs596

variable {n : ℕ}

theorem cont_eq_lem_50 : ContDiff ℝ ∞ (fun v : Space2 n => matrixNormSumDef v) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem complex_analytic_prop_of_cont_lem {Ω : Set (Space2 n)} {w : Space2 n → ℝ} (h_step_hyp_61992 : IsOpen Ω)
    (hw : ContinuousOn w Ω) : ConvexMeasureNs1542 Ω w := by
  refine ⟨hw.upperSemicontinuousOn, fun y hy => ⟨w y - 1, ?_⟩⟩
  exact ((hw.continuousAt (h_step_hyp_61992.mem_nhds hy)).eventually (lt_mem_nhds (sub_one_lt (w y)))).mono
    fun z hz => hz.le

theorem complex_analytic_prop_lem_38 (hP : IsConvexMeasureIffPred16) {Ω : Set (Space2 n)} {w : Space2 n → ℝ} (h_step_hyp_61992 : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (h_le_hyp_790 : ∀ y ∈ Ω, ∀ u, 0 ≤ derivDef_60 w y u) : IsConvexMeasureLePred104 Ω w := by
  refine (hP n Ω w h_step_hyp_61992 (complex_analytic_prop_of_cont_lem h_step_hyp_61992 hw.continuousOn)).1 ?_
  intro y hy ψ hψ hmax u
  have hwy : ContDiffAt ℝ 2 w y := (hw.contDiffAt (h_step_hyp_61992.mem_nhds hy)).of_le (by simp)
  exact (h_le_hyp_790 y hy u).trans (convex_measure_le_lem_3340 hwy (hψ.contDiffAt.of_le (by simp)) hmax u)

theorem complex_analytic_eq_lem_478 (hL : IsMatrixExistsPred148) (y x u : Space2 n) : derivDef_60 (fun z => matrixNormSumDef (z - y)) x u = matrixNormSumDef u := by
  have h := hL.2.1 (Space2 n) (Space2 n) matrixNormSumDef (fun z => z - y) x u
    ((cont_eq_lem_50 (n := n)).contDiffAt.of_le (by simp)) (analyticAt_id.sub analyticAt_const)
  have hd : fderiv ℂ (fun z : Space2 n => z - y) x = ContinuousLinearMap.id ℂ (Space2 n) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  rw [hd] at h
  simpa [Function.comp_def, hL.2.2.2 n] using h

theorem norm_sum_le_lem_128 (x u : Space2 n) : ‖star x ⬝ᵥ u‖ ^ 2 ≤ matrixNormSumDef x * matrixNormSumDef u := by
  have h1 : ‖star x ⬝ᵥ u‖ ≤ ∑ i, ‖x i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : (∑ i, ‖x i‖ * ‖u i‖) ^ 2 ≤ matrixNormSumDef x * matrixNormSumDef u := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖u i‖)
    simpa [matrixNormSumDef] using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

theorem log_le_lem_430 (hL : IsMatrixExistsPred148) {ε : ℝ} (hε : 0 < ε) (x u : Space2 n) :
    0 ≤ derivDef_60 (fun z => Real.log (matrixNormSumDef z + ε ^ 2)) x u := by
  have hN : 0 ≤ matrixNormSumDef x := Finset.sum_nonneg fun i _ => by positivity
  have hpos : 0 < matrixNormSumDef x + ε ^ 2 := by positivity
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε ^ 2)) (matrixNormSumDef x) :=
    (Real.contDiffAt_log.mpr hpos.ne').comp (matrixNormSumDef x) (contDiffAt_id.add contDiffAt_const)
  have h := hL.2.2.1 (Space2 n) (fun t : ℝ => Real.log (t + ε ^ 2)) matrixNormSumDef x u
    ((cont_eq_lem_50 (n := n)).contDiffAt.of_le (by simp)) hχ
  have core_arithmetic_eq_lem_3242 : deriv (fun t : ℝ => Real.log (t + ε ^ 2)) = fun t => (t + ε ^ 2)⁻¹ := by
    funext t
    rw [deriv_comp_add_const, Real.deriv_log]
  have has_deriv_eq_lem_62 : deriv (deriv fun t : ℝ => Real.log (t + ε ^ 2)) (matrixNormSumDef x) = -((matrixNormSumDef x + ε ^ 2) ^ 2)⁻¹ := by
    rw [core_arithmetic_eq_lem_3242, deriv_comp_add_const, deriv_inv]
  rw [show (fun z => Real.log (matrixNormSumDef z + ε ^ 2)) = (fun t : ℝ => Real.log (t + ε ^ 2)) ∘ matrixNormSumDef from rfl, h,
    has_deriv_eq_lem_62, core_arithmetic_eq_lem_3242, (hL.2.2.2 n x u).1, (hL.2.2.2 n x u).2]
  have hcs := norm_sum_le_lem_128 x u
  have hu : 0 ≤ matrixNormSumDef u := Finset.sum_nonneg fun i _ => by positivity
  have key : matrixNormSumDef x * matrixNormSumDef u ≤ (matrixNormSumDef x + ε ^ 2) * matrixNormSumDef u := by nlinarith
  rw [neg_mul, ← sub_eq_add_neg, sub_nonneg]
  calc ((matrixNormSumDef x + ε ^ 2) ^ 2)⁻¹ * ‖star x ⬝ᵥ u‖ ^ 2 ≤ ((matrixNormSumDef x + ε ^ 2) ^ 2)⁻¹ * ((matrixNormSumDef x + ε ^ 2) * matrixNormSumDef u) :=
        mul_le_mul_of_nonneg_left (hcs.trans key) (by positivity)
    _ = (matrixNormSumDef x + ε ^ 2)⁻¹ * matrixNormSumDef u := by field_simp

theorem complex_analytic_eq_lem_344 {f₁ f₂ : Space2 n → ℝ} {y : Space2 n} (h : f₁ =ᶠ[𝓝 y] f₂) (u : Space2 n) :
    derivDef_60 f₁ y u = derivDef_60 f₂ y u := by
  unfold derivDef_60
  rw [h.fderiv.fderiv_eq]

private def contLogNormDef : ℂ →L[ℂ] Space2 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

theorem log_norm_eq_zero_lem (hL : IsMatrixExistsPred148) {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    derivDef_60 (fun z : ℂ => Real.log (‖z‖ ^ 2)) w c = 0 := by
  set ι := contLogNormDef
  have hN : (fun z : ℂ => ‖z‖ ^ 2) = matrixNormSumDef ∘ ι := by
    funext z
    simp [matrixNormSumDef, ι, contLogNormDef]
  have h_le_hyp_790 : derivDef_60 (fun z : ℂ => ‖z‖ ^ 2) w c = ‖c‖ ^ 2 := by
    rw [hN, hL.2.1 ℂ (Space2 1) matrixNormSumDef ι w c ((cont_eq_lem_50 (n := 1)).contDiffAt.of_le (by simp))
      (ι.analyticAt w), ι.fderiv, (hL.2.2.2 1 (ι w) (ι c)).1]
    simp [matrixNormSumDef, ι, contLogNormDef]
  have hG : Differentiable ℝ (fun p : Space2 1 => (matrixNormSumDef p : ℂ)) :=
    (ofRealCLM.contDiff.comp (cont_eq_lem_50 (n := 1))).differentiable (by simp)
  have h_step_hyp_28732 : derivDef_8 (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) w c = star (ι w) ⬝ᵥ ι c := by
    rw [← (hL.2.2.2 1 (ι w) (ι c)).2]
    have hcomp : (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) = (fun p : Space2 1 => (matrixNormSumDef p : ℂ)) ∘ (ι.restrictScalars ℝ) := by
      funext z
      simp [matrixNormSumDef, ι, contLogNormDef]
    unfold derivDef_8
    rw [hcomp, fderiv_comp w (hG _) (ι.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  have zmodDef_48 : ‖star (ι w) ⬝ᵥ ι c‖ ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
    simp [dotProduct, ι, contLogNormDef, mul_pow]
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have h := hL.2.2.1 ℂ Real.log (fun z : ℂ => ‖z‖ ^ 2) w c ((contDiff_norm_sq ℂ).contDiffAt)
    (Real.contDiffAt_log.mpr hpos.ne')
  rw [show (fun z : ℂ => Real.log (‖z‖ ^ 2)) = Real.log ∘ (fun z : ℂ => ‖z‖ ^ 2) from rfl, h, h_le_hyp_790]
  rw [h_step_hyp_28732, zmodDef_48, Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem exp_norm_eq_of_diff_on_diff_lem (hL : IsMatrixExistsPred148) (hH : ConvexMeasureNs814) (hP : IsConvexMeasureIffPred16) {Ω : Set (Space2 n)}
    (h_step_hyp_61992 : IsOpen Ω) {h : Space2 n → ℂ} (hh : DifferentiableOn ℂ h Ω) {v : Space2 n → ℝ}
    (core_arithmetic_eq_lem_15176 : ContDiffOn ℝ ∞ v Ω) {Λ : ℝ} (hΛ : ∀ x ∈ Ω, ∀ u, derivDef_60 v x u ≤ Λ * matrixNormSumDef u) (y : Space2 n) :
    IsConvexMeasureLePred104 Ω (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * matrixNormSumDef (z - y))) := by
  have han : AnalyticOnNhd ℂ h Ω := ((hH n Ω h_step_hyp_61992).1 h hh).1
  have h_step_hyp_8682 : ContDiffOn ℝ ∞ h Ω := fun z hz =>
    ((han z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have h_step_hyp_41780 : ContDiff ℝ ∞ (fun z : Space2 n => matrixNormSumDef (z - y)) := cont_eq_lem_50.comp (contDiff_id.sub contDiff_const)
  have hE : ContDiffOn ℝ ∞ (fun z => -v z + Λ * matrixNormSumDef (z - y)) Ω :=
    core_arithmetic_eq_lem_15176.neg.add (contDiffOn_const.mul h_step_hyp_41780.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * matrixNormSumDef (z - y))) Ω :=
    ((contDiff_norm_sq ℂ).comp_contDiffOn h_step_hyp_8682).mul (Real.contDiff_exp.comp_contDiffOn hE)
  refine complex_analytic_prop_lem_38 hP h_step_hyp_61992 hW fun z hz u => ?_
  have h_mem_hyp_3560 : Ω ∈ 𝓝 z := h_step_hyp_61992.mem_nhds hz
  have h_step_hyp_59616 : ContDiffAt ℝ 2 (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * matrixNormSumDef (z - y))) z :=
    (hW.contDiffAt h_mem_hyp_3560).of_le (by simp)
  by_cases h0 : h z = 0
  · refine convex_measure_le_lem_510 h_step_hyp_59616 (Filter.Eventually.of_forall fun x => ?_) u
    dsimp only
    rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · set f₁ : Space2 n → ℝ := fun x => Real.log (‖h x‖ ^ 2)
    set f₂ : Space2 n → ℝ := fun x => (-1) * v x
    set f₃ : Space2 n → ℝ := fun x => Λ * matrixNormSumDef (x - y)
    have h_step_hyp_52662 : ContDiffAt ℝ 2 h z := (h_step_hyp_8682.contDiffAt h_mem_hyp_3560).of_le (by simp)
    have hpos : 0 < ‖h z‖ ^ 2 := by positivity
    have h_step_hyp_13012 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) (h z) :=
      (Real.contDiffAt_log.mpr hpos.ne').comp (h z) (contDiff_norm_sq ℂ).contDiffAt
    have h₁ : ContDiffAt ℝ 2 f₁ z := h_step_hyp_13012.comp z h_step_hyp_52662
    have h_step_hyp_30824 : ContDiffAt ℝ 2 v z := (core_arithmetic_eq_lem_15176.contDiffAt h_mem_hyp_3560).of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 f₂ z := contDiffAt_const.mul h_step_hyp_30824
    have h₃ : ContDiffAt ℝ 2 f₃ z := contDiffAt_const.mul (h_step_hyp_41780.contDiffAt.of_le (by simp))
    have heq : (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * matrixNormSumDef (z - y))) =ᶠ[𝓝 z]
        Real.exp ∘ (f₁ + (f₂ + f₃)) := by
      filter_upwards [(han z hz).continuousAt.eventually_ne h0] with x hx
      have hx2 : 0 < ‖h x‖ ^ 2 := by positivity
      simp only [Function.comp_apply, Pi.add_apply, f₁, f₂, f₃, Real.exp_add, Real.exp_log hx2]
      congr 2
      ring_nf
    rw [complex_analytic_eq_lem_344 heq u, hL.2.2.1 (Space2 n) Real.exp (f₁ + (f₂ + f₃)) z u (h₁.add (h₂.add h₃)) Real.contDiff_exp.contDiffAt,
      Real.deriv_exp, Real.deriv_exp, matrix_linear_eq_lem_13148 (g := f₂ + f₃) h₁ (h₂.add h₃), matrix_linear_eq_lem_13148 h₂ h₃]
    have l₁ : derivDef_60 f₁ z u = 0 := by
      rw [show f₁ = (fun w : ℂ => Real.log (‖w‖ ^ 2)) ∘ h from rfl,
        hL.2.1 (Space2 n) ℂ _ h z u h_step_hyp_13012 (han z hz), log_norm_eq_zero_lem hL h0]
    have l₂ : derivDef_60 f₂ z u = -derivDef_60 v z u := by
      rw [matrix_linear_eq_lem_3230 h_step_hyp_30824]; ring
    have l₃ : derivDef_60 f₃ z u = Λ * matrixNormSumDef u := by
      rw [matrix_linear_eq_lem_3230 (h_step_hyp_41780.contDiffAt.of_le (by simp)), complex_analytic_eq_lem_478 hL]
    rw [l₁, l₂, l₃]
    have := hΛ z hz u
    have hex := Real.exp_pos ((f₁ + (f₂ + f₃)) z)
    have : 0 ≤ Real.exp ((f₁ + (f₂ + f₃)) z) * (0 + (-derivDef_60 v z u + Λ * matrixNormSumDef u)) :=
      mul_nonneg hex.le (by linarith)
    nlinarith [sq_nonneg ‖derivDef_8 (fun x => (((f₁ + (f₂ + f₃)) x : ℝ) : ℂ)) z u‖]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ComplexAnalyticNs42
