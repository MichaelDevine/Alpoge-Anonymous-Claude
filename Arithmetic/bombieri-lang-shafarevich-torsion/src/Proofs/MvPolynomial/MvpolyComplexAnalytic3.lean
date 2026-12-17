import Proofs.Measure.MeasureIntegralMvpoly2

noncomputable section

open Filter Topology Metric
open scoped ContDiff NNReal

namespace aux_sym_5167.AuxNs5459.AuxNs376.MvpolyComplexNs14

variable {N R : ℕ}

private theorem of_complex_norm_lem_35 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : ‖A‖ < 1) : (1 - A).IsInvertible := by
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hA
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)) ?_ ?_
  · rw [← hu]; exact u.mul_inv
  · rw [← hu]; exact u.inv_mul

theorem complex_analytic_of_mvpoly_lem_19 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ)
    (X : AuxStruct22 N × AuxStruct22 R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : AuxStruct22 N) (c : AuxStruct22 R), ‖y‖ < T → ‖c‖ < ρ →
      MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c)) (Metric.ball 0 (T + 1)))
    (y : AuxStruct22 N) (c : AuxStruct22 R) (hy : ‖y‖ < T) (hc : ‖c‖ < ρ) : AnalyticAt ℂ X (y, c) := by
  obtain ⟨hfix, hlt, -, hlip⟩ := hX y c hy hc
  set x₀ := X (y, c)
  let f : (AuxStruct22 N × AuxStruct22 R) × (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) → Fin N → C(Set.Icc (0 : ℝ) 1, ℂ) :=
    fun q => q.2 - MeasureIntegralNs41.mvpolyComplexAevalDef_13 F q.1 q.2
  have hf : ContDiffAt ℂ ω f ((y, c), x₀) :=
    (analyticAt_snd.sub (MeasureIntegralNs41.complex_analytic_of_mvpoly_lem_11 F ((y, c), x₀))).contDiffAt
  have hP : DifferentiableAt ℂ (MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c)) x₀ :=
    ((MeasureIntegralNs41.complex_analytic_of_mvpoly_lem_11 F ((y, c), x₀)).comp
      (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun x => ((y, c), x)) x₀)).differentiableAt
  have h₁ : HasFDerivAt (fun x => f ((y, c), x))
      (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (AuxStruct22 N × AuxStruct22 R) _) x₀ :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right (y, c) x₀)
  have h₂ : HasFDerivAt (fun x => f ((y, c), x)) (1 - fderiv ℂ (MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c)) x₀) x₀ :=
    (hasFDerivAt_id x₀).sub hP.hasFDerivAt
  have hnorm : ‖fderiv ℂ (MeasureIntegralNs41.mvpolyComplexAevalDef_13 F (y, c)) x₀‖ < 1 := by
    have := norm_fderiv_le_of_lipschitzOn ℂ (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) hlip
    refine this.trans_lt ?_
    norm_num
  have hinv : (fderiv ℂ f ((y, c), x₀) ∘L ContinuousLinearMap.inr ℂ (AuxStruct22 N × AuxStruct22 R) _).IsInvertible := by
    rw [h₁.unique h₂]; exact of_complex_norm_lem_35 _ hnorm
  have aux_sym_2030 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hψ := hf.contDiffAt_implicitFunction aux_sym_2030 hinv
  have aux_sym_6294 := hf.implicitFunction_apply_self aux_sym_2030 hinv
  have aux_sym_398 := hf.eventually_apply_implicitFunction aux_sym_2030 hinv
  have aux_sym_706 : f ((y, c), x₀) = 0 := sub_eq_zero.2 hfix.symm
  simp only [aux_sym_706] at aux_sym_398
  have hball : ∀ᶠ p in 𝓝 (y, c), hf.implicitFunction aux_sym_2030 hinv p ∈ ball (0 : Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)) (T + 1) :=
    hψ.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by rw [aux_sym_6294]; exact mem_ball_zero_iff.2 hlt))
  have hy' : ∀ᶠ p in 𝓝 (y, c), ‖p.1‖ < T ∧ ‖p.2‖ < ρ :=
    ((continuous_norm.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hy).and
      ((continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const hc)
  have heq : hf.implicitFunction aux_sym_2030 hinv =ᶠ[𝓝 (y, c)] X := by
    filter_upwards [aux_sym_398, hball, hy'] with p hp hb ⟨h1, h2⟩
    obtain ⟨-, -, huniq, -⟩ := hX p.1 p.2 h1 h2
    exact huniq _ (mem_ball_zero_iff.1 hb).le (sub_eq_zero.1 hp).symm
  exact hψ.analyticAt.congr heq

end aux_sym_5167.AuxNs5459.AuxNs376.MvpolyComplexNs14
