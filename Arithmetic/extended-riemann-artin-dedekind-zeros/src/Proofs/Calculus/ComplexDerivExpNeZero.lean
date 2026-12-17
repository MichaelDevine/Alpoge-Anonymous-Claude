module

public import Proofs.NumberField.NumberFieldComplexDeriv

@[expose] public section

namespace aux_sym_9833.AuxNs1361

open Complex

theorem complex_deriv_ne_zero_of_exp_lem {P h G F : ℂ → ℂ} (m : ℕ)
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + m / (w - 1))) w)
    (hF : ∀ w : ℂ, 1 < w.re → F w = exp (P w + h w)) :
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {w : ℂ | 1 / 2 < w.re} ∧
      (∀ w : ℂ, 1 < w.re → Z w = (w - 1) ^ m * F w) ∧ ∀ w : ℂ, 1 / 2 < w.re → Z w ≠ 0 := by
  have h_step_6520 := complex_lt_lem_5 (1 / 2)
  have hφ : DifferentiableOn ℂ (fun w => deriv h w - G w) {w : ℂ | 1 / 2 < w.re} :=
    (hh.deriv h_step_6520).sub hG
  obtain ⟨U, hU⟩ := aux_sym_9833.complex_deriv_lt_lem_11 hφ
  set Ψ : ℂ → ℂ := fun w => (m : ℂ) * log (w - 1) + P w + h w with hΨ
  have h_step_3514 : ∀ w : ℂ, 1 < w.re → HasDerivAt Ψ (deriv h w - G w) w := by
    intro w hw
    have hw1 : w - 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have aux_sym_5417 : HasDerivAt (fun t => (m : ℂ) * log (t - 1)) ((m : ℂ) * (1 / (w - 1))) w :=
      (((hasDerivAt_id w).sub_const 1).clog hw1).const_mul (m : ℂ)
    have h_step_21191 : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (h_step_6520.mem_nhds (by simp only [Set.mem_setOf_eq]; linarith))).hasDerivAt
    convert (aux_sym_5417.add (hP w hw)).add h_step_21191 using 1
    ring
  have aux_sym_3753 := complex_lt_lem_5 1
  have hsub : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | 1 / 2 < w.re} := fun w hw => by
    simp only [Set.mem_setOf_eq] at hw ⊢
    linarith
  have hD : DifferentiableOn ℂ (fun w => U w - Ψ w) {w : ℂ | 1 < w.re} := fun w hw =>
    ((hU w (hsub hw)).differentiableAt.sub (h_step_3514 w hw).differentiableAt).differentiableWithinAt
  have hD' : Set.EqOn (deriv fun w => U w - Ψ w) 0 {w : ℂ | 1 < w.re} := fun w hw => by
    have hd := ((hU w (hsub hw)).sub (h_step_3514 w hw)).deriv
    rw [sub_self] at hd
    rw [Pi.zero_apply]
    exact hd
  obtain ⟨a, ha⟩ := aux_sym_3753.exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    hD hD'
  refine ⟨fun w => exp (U w - a), fun w hw => ?_, fun w hw => ?_, fun w _ => exp_ne_zero _⟩
  · exact ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt
  · have h1 : U w - a = Ψ w := by linear_combination ha w hw
    have hw0 : w - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at this
      linarith
    show exp (U w - a) = (w - 1) ^ m * F w
    rw [h1, hF w hw, hΨ]
    simp only [add_assoc, exp_add, exp_nat_mul, exp_log hw0]

end aux_sym_9833.AuxNs1361
