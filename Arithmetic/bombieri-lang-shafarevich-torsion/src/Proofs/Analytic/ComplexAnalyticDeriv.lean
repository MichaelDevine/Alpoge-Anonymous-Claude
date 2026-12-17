import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureIntegralMvpoly2
import Proofs.MvPolynomial.MvpolyComplexCompactLe
import Proofs.MvPolynomial.MvpolyComplexAnalytic3
import Proofs.Measure.MeasureIntegralMvpoly5
import Proofs.Derivation.DerivationMvpolyMatrix15

namespace aux_sym_5167.AuxNs5459.AuxNs376

theorem aux_lem_26216 : auxDef_12736 := by
  intro hC N n C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have h_step_4497 : 0 < T₁ := by positivity
  obtain ⟨ρ, hρ, X, hX⟩ := AuxNs229.complex_dist_le_of_mvpoly_lem C.field T₁ h_step_4497
  have han : ∀ (y : AuxStruct22 N) (c : AuxStruct22 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ X (y, c) :=
    fun y c hy hc => MvpolyComplexNs14.complex_analytic_of_mvpoly_lem_19 C.field T₁ ρ X hX y c hy hc
  obtain ⟨h_step_18679, aux_sym_2511⟩ := MeasureIntegralNs4.complex_deriv_lt_of_mvpoly_lem C.field T₁ ρ hρ X hX han
  set one : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  set E : AuxStruct22 N × AuxStruct22 C.R → AuxStruct22 N := fun p l => X p l one with hE
  have h_step_4466 : ∀ (y : AuxStruct22 N) (c : AuxStruct22 C.R), ‖y‖ < T₁ → ‖c‖ < ρ → AnalyticAt ℂ E (y, c) := by
    intro y c hy hc
    rw [analyticAt_pi_iff]
    intro l
    exact ((ContinuousMap.evalCLM ℂ one).comp (ContinuousLinearMap.proj l)).analyticAt _ |>.comp (han y c hy hc)
  refine ⟨ρ / 8, by positivity, E, fun y hy => ?_⟩
  have hy₁ : ‖y‖ < T₁ := by rw [hT₁]; linarith [le_abs_self T]
  have h_step_4308 : E (y, 0) = y := h_step_18679 y hy₁
  refine ⟨h_step_4308, fun c => ?_, fun c hc => ?_⟩
  · have h1 := aux_sym_2511 y c 0 hy₁ (by simpa using half_pos hρ)
    have h2 : HasDerivAt (fun s : ℂ => E (y, s • c)) (fderiv ℂ E (y, 0) (0, (1 : ℂ) • c)) 0 := by
      have hd : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, 0) :=
        ((h_step_4466 y 0 hy₁ (by simpa using hρ)).differentiableAt).hasFDerivAt
      have hl : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : AuxStruct22 N), (1 : ℂ) • c) 0 :=
        (hasDerivAt_const (0 : ℂ) y).prodMk ((hasDerivAt_id (0 : ℂ)).smul_const c)
      exact hd.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hl (by simp)
    have h3 := h2.unique h1
    simp only [one_smul, zero_smul] at h3
    rw [h3]
    exact congrArg (fun z => aux_decl_119 C.field z c) (by simpa using h_step_4308)
  · have h_step_30987 : ‖c‖ ≤ ρ / 8 := by simpa using hc
    have hc' : ‖c‖ < ρ := by linarith
    have hg : ∀ t ∈ Metric.ball (0    : ℂ) 3,
        HasDerivAt (fun t : ℂ => E (y, t • c)) (aux_decl_119 C.field (E (y, t • c)) c) t := by
      intro t ht
      have aux_sym_1982 : ‖t‖ < 3 := by simpa using ht
      have : ‖t • c‖ < ρ / 2 := by
        rw [norm_smul]
        calc ‖t‖ * ‖c‖ ≤ 3 * (ρ / 8) := by
              apply mul_le_mul aux_sym_1982.le h_step_30987 (norm_nonneg _) (by norm_num)
          _ < ρ / 2 := by linarith
      exact aux_sym_2511 y c t hy₁ this
    have hg0 : E (y, (0 : ℂ) • c) = y := by simpa using h_step_4308
    have hg1 : E (y, (1 : ℂ) • c) = E (y, c) := by simp
    refine ⟨h_step_4466 y c hy₁ hc', fun aux_sym_2202 => ?_, fun aux_sym_7472 => ?_⟩
    · have := DerivationMvpolyNs43.aux_sym_2383 hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact aux_sym_2202)
      rwa [hg1] at this
    · have := DerivationMvpolyNs43.mem_of_complex_deriv_lem_3 hC C c (fun t : ℂ => E (y, t • c)) hg (by rw [hg0]; exact aux_sym_7472)
      rwa [hg1] at this

end aux_sym_5167.AuxNs5459.AuxNs376
