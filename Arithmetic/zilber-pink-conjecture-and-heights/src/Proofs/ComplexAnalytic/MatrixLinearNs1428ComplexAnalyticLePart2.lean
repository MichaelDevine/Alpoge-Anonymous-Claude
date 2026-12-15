import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ContStruct10

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma complex_analytic_le_of_abs_lem {u : ℂ} (core_arithmetic_eq_of_has_deriv_lem_2 : |u.re| ≤ 1) (core_arithmetic_eq_of_has_deriv_lem : 1 ≤ u.im) :
    0 ≤ ackermannBound u ∧ ackermannBound u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have h_eq_hyp_5738 : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp core_arithmetic_eq_of_has_deriv_lem_2
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [ackermannBound, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 core_arithmetic_eq_of_has_deriv_lem) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma complex_analytic_eq_of_det_lem_8 (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162) {g : ℕ} {γ : IsMultiplicativeSpectrumPoint g} {v : complexAnalyticDef_90 g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : complexAnalyticDef_36 γ⁻¹ (complexAnalyticDef_36 γ v) = v := by
  have h := (((complex_analytic_mem_lem_50 g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (complex_analytic_mem_lem_50 g v).1] at h
  exact h.symm

private lemma complex_analytic_eq_of_det_lem_10 (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162) {g : ℕ} {γ : IsMultiplicativeSpectrumPoint g} {v : complexAnalyticDef_90 g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : complexAnalyticDef_36 γ (complexAnalyticDef_36 γ⁻¹ v) = v := by
  have h := complex_analytic_eq_of_det_lem_8 complex_analytic_mem_lem_50 (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem complex_analytic_eq_lem_384 : IsComplexAnalyticEqPred268 := by
  intro complex_analytic_mem_lem_50 analytic_eq_lem_38 linear_recurrence_eq_lem_320 g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨h_le_hyp_12708, h_step_hyp_63176, h_step_hyp_57552⟩ := hφ.submodule_mem_lem_284
  have hI : I ∈ MatrixLinearNs4 := by simp [MatrixLinearNs4]
  obtain ⟨r, hr, 𝓑, h_step_hyp_25524, h_finite_hyp_156, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! mvpolyPolyDef_1138 h_step_hyp_53510 using linear_recurrence_eq_lem_320 g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ h_step_hyp_25524.toFinset, |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ h_step_hyp_25524.toFinset, |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have h_log_le_hyp_1004 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨h_le_hyp_12708 * Real.log A + 3 * h_le_hyp_12708, fun u core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem q hq => ?_⟩
  have hu : u ∈ MatrixLinearNs4 := show 0 < u.im by linarith
  obtain ⟨β, h_step_hyp_40156, h_mem_hyp_2256, h_eq_hyp_2298⟩ := analytic_eq_lem_38 g d e h S Γ hS f hf hfh u hu q hq
  subst h_mem_hyp_2256
  have prop_fld_860 : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, h_step_hyp_6148⟩ := hcov _ (h_eq_hyp_2298 I hI) prop_fld_860
  have h_step_hyp_1728 : β I = IsAbsEqPred26 γ (σ (f I)) := h_step_hyp_6148
  have h_eq_hyp_1808 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ MatrixLinearNs4, (f v, IsAbsEqPred26 γ⁻¹ (β v)) ∈ S := fun v core_arithmetic_eq_lem_15176 => hS.schemes_curves_eq_lem_248 _ h_eq_hyp_1808 _ (h_eq_hyp_2298 v core_arithmetic_eq_lem_15176)
  have h_log_height_hyp_40 : (f I, σ (f I)) ∈ S := (h_finite_hyp_156 σ hσ).2 _ prop_fld_860
  have hbase : complexAnalyticDef_36 γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [h_step_hyp_1728]
    exact complex_analytic_eq_of_det_lem_8 complex_analytic_mem_lem_50 ((hS.mem _ h_log_height_hyp_40).2 γ hγ)
  let α : ℂ → complexAnalyticDef_90 g' := fun v => X.pr (complexAnalyticDef_36 γ⁻¹ (β v).1)
  have h_analytic_hyp_12 : AnalyticOnNhd ℂ α MatrixLinearNs4 := by
    intro v core_arithmetic_eq_lem_15176
    have hden := (hS.mem _ (h_eq_hyp_2298 v core_arithmetic_eq_lem_15176)).2 _ h_eq_hyp_1808
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (h_step_hyp_40156 v core_arithmetic_eq_lem_15176)
    have ha : AnalyticAt ℂ (complexAnalyticDef_36 γ⁻¹) (β v).1 := ((complex_analytic_mem_lem_50 g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => complexAnalyticDef_36 γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (complexAnalyticDef_36 γ⁻¹ (β v).1) := (X.matrix_linear_eq_lem_6810 _ (hS' v core_arithmetic_eq_lem_15176)).1
    exact hp.comp (f := fun y => complexAnalyticDef_36 γ⁻¹ (β y).1) hc
  have h_step_hyp_57634 : Set.MapsTo α MatrixLinearNs4 (ArtinGaloisNs2080 g') := fun v core_arithmetic_eq_lem_15176 => (X.matrix_linear_eq_lem_6810 _ (hS' v core_arithmetic_eq_lem_15176)).2
  have abs_sum_le_lem_246 : X.pr (σ (f I)).1 ∈ ArtinGaloisNs2080 g' := (X.matrix_linear_eq_lem_6810 _ h_log_height_hyp_40).2
  have h_step_hyp_47452 : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have matrix_eq_zero_lem_168 := h_step_hyp_53510 _ abs_sum_le_lem_246 α h_analytic_hyp_12 h_step_hyp_57634 h_step_hyp_47452 u hu
  have h_mem_hyp_576 : φ (X.pr (β u).1) = φ (α u) := by
    have polynomial_rings_eq_lem_774 : complexAnalyticDef_36 γ (complexAnalyticDef_36 γ⁻¹ (β u).1) = (β u).1 :=
      complex_analytic_eq_of_det_lem_10 complex_analytic_mem_lem_50 ((hS.mem _ hq).2 _ h_eq_hyp_1808)
    have he := X.zmod_eq_lem_226 ⟨γ, hγ⟩ (f u, IsAbsEqPred26 γ⁻¹ (β u)) (hS' u hu)
    dsimp only [IsAbsEqPred26] at he
    rw [polynomial_rings_eq_lem_774] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (h_step_hyp_57634 hu)
  obtain ⟨core_arithmetic_exists_lem_758, h_step_hyp_51584⟩ := complex_analytic_le_of_abs_lem core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have hy : 0 < u.im := hu
  have h_eq_hyp_1114 : |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ h_step_hyp_25524.toFinset, |mvpolyPolyDef_1138 (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |mvpolyPolyDef_1138 (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (h_step_hyp_25524.mem_toFinset.2 hσ)
  have h_eq_hyp_7082 : 1 ≤ u.im ^ 3 := one_le_pow₀ core_arithmetic_eq_of_has_deriv_lem
  have hbound : ∀ i j, |IsAbsExistsPred380 (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have prop_fld_1940 : ackermannBound u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ core_arithmetic_exists_lem_758 h_step_hyp_51584 3
    have h1 : mvpolyPolyDef_1138 (X.pr (σ (f I)).1) * ackermannBound u ^ 3 ≤ |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)| * ackermannBound u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg core_arithmetic_exists_lem_758 3)
    have h2 : |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)| * ackermannBound u ^ 3 ≤ |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left prop_fld_1940 (abs_nonneg _)
    have h3 : |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ h_step_hyp_25524.toFinset, |mvpolyPolyDef_1138 (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |IsAbsExistsPred380 (α u) i j| ≤ mvpolyPolyDef_1138 (X.pr (σ (f I)).1) * ackermannBound u ^ 3 := matrix_eq_zero_lem_168 i j
      _ ≤ |mvpolyPolyDef_1138 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have h_eq_hyp_5782 := h_step_hyp_57552 (α u) (h_step_hyp_57634 hu) _ hX2 hbound
  have diff_on_diff_exists_lem_8 : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have h_log_height_hyp_32 : 0 ≤ Real.log u.im := Real.log_nonneg core_arithmetic_eq_of_has_deriv_lem
  rw [h_mem_hyp_576]
  rw [diff_on_diff_exists_lem_8] at h_eq_hyp_5782
  nlinarith [mul_nonneg (mul_nonneg h_step_hyp_63176 h_log_le_hyp_1004) h_log_height_hyp_32]

end MatrixLinearNs2372.MatrixLinearNs1428
