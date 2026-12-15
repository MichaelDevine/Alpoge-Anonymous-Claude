import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs660
open Arithmetic2.Hyperbolic
variable {n : ℕ}

private def contDef_46 : Space2 (n + 1) →L[ℂ] Space2 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma convex_measure_eq_lem_4298 : ⇑(contDef_46 : Space2 (n + 1) →L[ℂ] Space2 n) = Fin.tail := rfl

private lemma convex_measure_eq_lem_3314 :
    ⇑((contDef_46 : Space2 (n + 1) →L[ℂ] Space2 n).restrictScalars ℝ) = Fin.tail := rfl

private lemma cont_eq_lem_50 {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (matrixNormSumDef : Space2 m → ℝ) := by
  unfold matrixNormSumDef
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma convex_measure_eq_lem_5888 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v w : E) :
    derivDef_32 g y (v + w) = derivDef_32 g y v + derivDef_32 g y w := by
  simp only [derivDef_32, smul_add, map_add]; ring

private lemma convex_measure_eq_lem_6874 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v : E) (c : ℂ) :
    derivDef_32 g y (c • v) = (starRingEnd ℂ) c * derivDef_32 g y v := by
  have h1 : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [← mul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have : I * (↑c.re + ↑c.im * I) = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hc : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  set D := fderiv ℝ g y
  have e1 : D (c • v) = c.re • D v + c.im • D (I • v) := by
    rw [h1, D.map_add, D.map_smul, D.map_smul]
  have e2 : D (I • c • v) = (-c.im) • D v + c.re • D (I • v) := by
    rw [h2, D.map_add, D.map_smul, D.map_smul]
  simp only [derivDef_32]
  rw [e1, e2, hc]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (↑c.im * D (I • v) / 2) * Complex.I_sq

private lemma convex_measure_eq_zero_lem_630 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y : E) :
    derivDef_32 g y 0 = 0 := by
  simp [derivDef_32]

private lemma sum_eq_lem_1526 {m : ℕ} (g : Space2 m → ℂ) (y v : Space2 m) :
    derivDef_32 g y v = ∑ j, (starRingEnd ℂ) (v j) * derivDef_32 g y (convexMeasureDef_898 j) := by
  have core_arithmetic_eq_lem_15176 : v = ∑ j, v j • convexMeasureDef_898 j := by
    ext i; simp [convexMeasureDef_898, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [core_arithmetic_eq_lem_15176]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [convex_measure_eq_zero_lem_630]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, convex_measure_eq_lem_5888, convex_measure_eq_lem_6874, ih]

private lemma norm_sum_le_lem_42 {m : ℕ} (a b : Fin m → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma norm_le_lem_336 {m : ℕ} (g : Space2 m → ℂ) (y v : Space2 m) :
    ‖derivDef_32 g y v‖ ^ 2 ≤ (matrixNormSumDef fun j => derivDef_32 g y (convexMeasureDef_898 j)) * matrixNormSumDef v := by
  rw [sum_eq_lem_1526]
  refine (norm_sum_le_lem_42 _ _).trans (le_of_eq ?_)
  simp only [matrixNormSumDef, Complex.norm_conj]; ring


private lemma has_deriv_log_eq_lem_2 (l : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => l * Real.log (1 + y)) (l * (1 / (1 + x))) x :=
  (((hasDerivAt_id' x).const_add 1).log hx.ne').const_mul l

private lemma deriv_log_eq_lem_6 (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y => l * Real.log (1 + y)) x = l * (1 / (1 + x)) ∧
      deriv (deriv fun y => l * Real.log (1 + y)) x = l * (-1 / (1 + x) ^ 2) := by
  refine ⟨(has_deriv_log_eq_lem_2 l (by linarith)).deriv, ?_⟩
  have he : (deriv fun y => l * Real.log (1 + y)) =ᶠ[𝓝 x] fun y => l * (1 + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < x by linarith)] with y hy
    rw [(has_deriv_log_eq_lem_2 l (by linarith [mem_Ioi.mp hy])).deriv, one_div]
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' x).const_add 1).inv (by linarith : (1 : ℝ) + x ≠ 0)).const_mul l
  exact h.deriv

private lemma log_le_lem_698 (hL : IsMatrixExistsPred148) {l : ℝ} (hl : 0 < l) (q v : Space2 (n + 1)) :
    l * matrixNormSumDef (Fin.tail v) / (1 + matrixNormSumDef (Fin.tail q)) ^ 2 ≤
      derivDef_60 (fun q => l * Real.log (1 + matrixNormSumDef (Fin.tail q))) q v := by
  obtain ⟨-, h2, h3, h4⟩ := hL
  have hN : 0 ≤ matrixNormSumDef (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ matrixNormSumDef (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
  have h_step_hyp_26390 : ContDiff ℝ 2 (fun q : Space2 (n + 1) => matrixNormSumDef (Fin.tail q)) :=
    cont_eq_lem_50.comp (contDef_46.restrictScalars ℝ).contDiff
  have h_le_hyp_790 : derivDef_60 (fun q : Space2 (n + 1) => matrixNormSumDef (Fin.tail q)) q v = matrixNormSumDef (Fin.tail v) := by
    have han : AnalyticAt ℂ (Fin.tail : Space2 (n + 1) → Space2 n) q := by
      rw [← convex_measure_eq_lem_4298]; exact contDef_46.analyticAt q
    have := h2 (Space2 (n + 1)) (Space2 n) matrixNormSumDef Fin.tail q v cont_eq_lem_50.contDiffAt han
    rw [show (fun q : Space2 (n + 1) => matrixNormSumDef (Fin.tail q)) = matrixNormSumDef ∘ Fin.tail from rfl, this]
    rw [show fderiv ℂ (Fin.tail : Space2 (n + 1) → Space2 n) q = contDef_46 by
      rw [← convex_measure_eq_lem_4298]; exact contDef_46.fderiv]
    exact (h4 n _ _).1
  have h_step_hyp_28732 : derivDef_8 (fun z : Space2 (n + 1) => ((matrixNormSumDef (Fin.tail z) : ℝ) : ℂ)) q v = star (Fin.tail q) ⬝ᵥ Fin.tail v := by
    have hG : DifferentiableAt ℝ (fun z : Space2 n => (matrixNormSumDef z : ℂ)) (Fin.tail q) :=
      Complex.ofRealCLM.differentiableAt.comp _ (cont_eq_lem_50 (k := 1)).differentiable_one.differentiableAt
    have hfd := fderiv_comp q hG ((contDef_46.restrictScalars ℝ).differentiableAt)
    rw [show fderiv ℝ (Fin.tail : Space2 (n + 1) → Space2 n) q = contDef_46.restrictScalars ℝ by
      rw [← convex_measure_eq_lem_3314]; exact (contDef_46.restrictScalars ℝ).fderiv] at hfd
    have := (h4 n (Fin.tail q) (Fin.tail v)).2
    simp only [derivDef_8] at this ⊢
    erw [hfd]
    exact this
  have h_step_hyp_52644 : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) (matrixNormSumDef (Fin.tail q)) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by positivity))
  have hχ := h3 (Space2 (n + 1)) (fun x => l * Real.log (1 + x)) (fun q => matrixNormSumDef (Fin.tail q)) q v
    h_step_hyp_26390.contDiffAt h_step_hyp_52644
  obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := deriv_log_eq_lem_6 l hN
  rw [show (fun q : Space2 (n + 1) => l * Real.log (1 + matrixNormSumDef (Fin.tail q))) =
    (fun x => l * Real.log (1 + x)) ∘ (fun q => matrixNormSumDef (Fin.tail q)) from rfl, hχ, h_le_hyp_790, h_step_hyp_28732, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62]
  have hP : ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2 ≤ matrixNormSumDef (Fin.tail q) * matrixNormSumDef (Fin.tail v) := by
    have := norm_sum_le_lem_42 (fun i => star (Fin.tail q i)) (Fin.tail v)
    simpa [dotProduct, matrixNormSumDef, norm_star] using this
  set N := matrixNormSumDef (Fin.tail q)
  set V := matrixNormSumDef (Fin.tail v)
  set P := ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2
  have key : l * (1 / (1 + N)) * V + l * (-1 / (1 + N) ^ 2) * P - l * V / (1 + N) ^ 2 =
      l * (N * V - P) / (1 + N) ^ 2 := by
    field_simp; ring
  have : 0 ≤ l * (N * V - P) / (1 + N) ^ 2 :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.2 hP)) (by positivity)
  linarith

private lemma diff_cont_eq_lem_6 : Continuous (Fin.tail : Space2 (n + 1) → Space2 n) := by
  rw [← convex_measure_eq_lem_4298]; exact contDef_46.continuous

private lemma convex_measure_eq_of_diff_lem_14 {g : Space2 n → ℂ} {q : Space2 (n + 1)} (hg : DifferentiableAt ℝ g (Fin.tail q))
    (v : Space2 (n + 1)) : derivDef_32 (fun q => g (Fin.tail q)) q v = derivDef_32 g (Fin.tail q) (Fin.tail v) := by
  have hfd := fderiv_comp q hg ((contDef_46.restrictScalars ℝ).differentiableAt)
  rw [show fderiv ℝ (Fin.tail : Space2 (n + 1) → Space2 n) q = contDef_46.restrictScalars ℝ by
    rw [← convex_measure_eq_lem_3314]; exact (contDef_46.restrictScalars ℝ).fderiv] at hfd
  simp only [derivDef_32]
  erw [hfd]
  rfl

theorem abs_mem_of_cont_lem (hL : IsMatrixExistsPred148) {Ω : Set (Space2 (n + 1))} (h_step_hyp_61992 : IsOpen Ω) {root : Space2 (n + 1) → ℂ}
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ContinuousOn root Ω) {U : Set (Space2 n)} (hUo : IsOpen U) {t : Space2 n → ℂ} (ht : ContinuousOn t U)
    (heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q'))
    {y₀ : Space2 n} {r : ℝ} (hU : closedBall y₀ r ⊆ U) {g : Space2 n → ℂ} (hg : IsSuppSubsetPred4 (ball y₀ r) g) {l : ℝ}
    (hl : 0 < l) :
    CoreArithmeticNs2390 Ω ({q : Space2 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q => g (Fin.tail q))
      ({q : Space2 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q =>
        (1 + matrixNormSumDef (Fin.tail q)) ^ 2 / l * matrixNormSumDef fun j => derivDef_32 g (Fin.tail q) (convexMeasureDef_898 j))
      fun q => l * Real.log (1 + matrixNormSumDef (Fin.tail q)) := by
  have matrix_linear_mem_lem_2216 : ContDiff ℝ ∞ g := hg.1
  have primeSpectrumIdealPrimeDef : tsupport g ⊆ closedBall y₀ r := hg.2.2.trans ball_subset_closedBall
  have hg0 : ∀ ξ, ξ ∉ closedBall y₀ r → g ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => hξ (primeSpectrumIdealPrimeDef h)
  have h_step_hyp_24234 : ∀ ξ, ξ ∉ closedBall y₀ r → ∀ v, derivDef_32 g ξ v = 0 := by
    intro ξ hξ v
    have : fderiv ℝ g ξ = 0 := by
      by_contra h
      exact hξ (primeSpectrumIdealPrimeDef (support_fderiv_subset ℝ h))
    simp [derivDef_32, this]
  set S : Set (Space2 (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with h_step_hyp_43226
  set k : Space2 n → ℝ := fun ξ => (1 + matrixNormSumDef ξ) ^ 2 / l * matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j) with hk
  have core_arithmetic_exists_lem_758 : ∀ ξ, ξ ∉ closedBall y₀ r → k ξ = 0 := by
    intro ξ hξ; simp [hk, h_step_hyp_24234 ξ hξ, matrixNormSumDef]
  have h_step_hyp_2322 : ∀ m : ℕ, Continuous (matrixNormSumDef : Space2 m → ℝ) := fun m => (cont_eq_lem_50 (k := 0)).continuous
  have h_cont_hyp_248 : Continuous k := by
    have hD : ∀ j, Continuous fun ξ => derivDef_32 g ξ (convexMeasureDef_898 j) := by
      intro j
      have hfc := matrix_linear_mem_lem_2216.continuous_fderiv (by simp)
      simp only [derivDef_32]
      fun_prop
    have hN : Continuous fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j) := by
      simp only [matrixNormSumDef]; fun_prop
    simp only [hk]
    exact (((continuous_const.add (h_step_hyp_2322 n)).pow 2).div_const l).mul hN
  have hloc : ∀ q ∈ Ω,
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] (fun q => g (Fin.tail q)) ∧
        (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] (fun q => k (Fin.tail q))) ∨
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] 0 ∧ (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] 0) := by
    intro q hq
    by_cases h_mem_hyp_2486 : q ∈ S
    · left
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ q' in 𝓝 q, q' ∈ S := by
        filter_upwards [heq q hq h_mem_hyp_2486.1 h_mem_hyp_2486.2,
          diff_cont_eq_lem_6.continuousAt.preimage_mem_nhds (hUo.mem_nhds h_mem_hyp_2486.1)] with q' h1 h2
        exact ⟨h2, h1⟩
      constructor <;> filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with q' hq' <;> simp [Set.indicator_of_mem hq']
    · right
      by_cases h_mem_hyp_3974 : Fin.tail q ∈ U
      · have coeff_ne_zero_of_val_lem : root q ≠ t (Fin.tail q) := fun h => h_mem_hyp_2486 ⟨h_mem_hyp_3974, h⟩
        have hc : ContinuousAt (fun q' => root q' - t (Fin.tail q')) q :=
          (witt_subspace_prop_of_mvpoly_poly_lem_138.continuousAt (h_step_hyp_61992.mem_nhds hq)).sub
            ((ht.continuousAt (hUo.mem_nhds h_mem_hyp_3974)).comp diff_cont_eq_lem_6.continuousAt)
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ q' in 𝓝 q, q' ∉ S := by
          filter_upwards [hc.eventually_ne (sub_ne_zero.2 coeff_ne_zero_of_val_lem)] with q' h hS'
          exact h (sub_eq_zero.2 hS'.2)
        constructor <;> filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with q' hq' <;> simp [Set.indicator_of_notMem hq']
      · have h_step_hyp_45578 : Fin.tail q ∉ closedBall y₀ r := fun h => h_mem_hyp_3974 (hU h)
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ q' in 𝓝 q, (Fin.tail q' : Space2 n) ∉ closedBall y₀ r :=
          diff_cont_eq_lem_6.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds h_step_hyp_45578)
        constructor <;> filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with q' hq' <;>
          by_cases h : q' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hg0 _ hq', core_arithmetic_exists_lem_758 _ hq']
  have hgt : ContDiff ℝ ∞ fun q : Space2 (n + 1) => g (Fin.tail q) :=
    matrix_linear_mem_lem_2216.comp (contDef_46.restrictScalars ℝ).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hloc q hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hgt.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
  · refine ContDiff.contDiffOn ?_
    refine contDiff_const.mul (ContDiff.log (contDiff_const.add
      (cont_eq_lem_50.comp (contDef_46.restrictScalars ℝ).contDiff)) fun q => ?_)
    have : 0 ≤ matrixNormSumDef (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    change 1 + matrixNormSumDef (Fin.tail q) ≠ 0
    positivity
  · intro q hq
    rcases hloc q hq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ((h_cont_hyp_248.comp diff_cont_eq_lem_6).continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
    · exact (continuous_const.continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
  · intro q hq
    have hN : 0 ≤ matrixNormSumDef (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    have h_le_hyp_10258 : 0 ≤ k (Fin.tail q) := by
      simp only [hk]
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    refine ⟨Set.indicator_nonneg (fun q' _ => ?_) q, fun v => ⟨?_, ?_⟩⟩
    · have : 0 ≤ matrixNormSumDef (Fin.tail q') := Finset.sum_nonneg fun _ _ => by positivity
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hV : 0 ≤ matrixNormSumDef (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (by positivity) (log_le_lem_698 hL hl q v)
    · rcases hloc q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : derivDef_32 (S.indicator fun q => g (Fin.tail q)) q v = derivDef_32 g (Fin.tail q) (Fin.tail v) := by
          rw [← convex_measure_eq_of_diff_lem_14 (matrix_linear_mem_lem_2216.differentiable (by simp)).differentiableAt v]
          simp only [derivDef_32, h1.fderiv_eq]
        rw [hd, h2.eq_of_nhds]
        refine (norm_le_lem_336 g (Fin.tail q) (Fin.tail v)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_le_lem_698 hL hl q v) h_le_hyp_10258)
        simp only [hk]
        field_simp
      · have hd : derivDef_32 (S.indicator fun q => g (Fin.tail q)) q v = 0 := by
          simp only [derivDef_32, h1.fderiv_eq]; simp
        rw [hd, h2.eq_of_nhds]
        simp

end Arithmetic2.Hyperbolic.ConvexMeasureNs660
