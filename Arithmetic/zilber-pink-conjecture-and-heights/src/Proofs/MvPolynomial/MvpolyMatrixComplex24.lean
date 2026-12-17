import Proofs.MvPolynomial.MvpolyPolySubmodule15
import Proofs.MvPolynomial.MvpolyMatrixComplexIff
import Proofs.Matrix.MatrixDetLinearMap13

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.C
open aux_sym_9078 aux_sym_9078.aux_sym_5475 aux_sym_9078.AuxNs20 aux_sym_9078.AuxNs20.aux_sym_1701 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem aux_lem_10816 {N J : Type} {φ : N → complexDef_360 g → ℂ} {cf : J → aux_sym_2563 g → complexDef_360 g → ℂ} {Q : (aux_sym_2563 g → ℂ) → aux_sym_3628 g → Prop}
    (hQ : ∀ d z, (∀ n, φ n z = 0) ∧ (∀ l, ∑ a, d a * cf l a z = 0) → Q d (sym z)) {v : aux_sym_2563 g → ℤ} {p : complexDef_360 g}
    (hp : aux_sym_7103 g ∈ 𝓝 p) (h : aux_sym_1905 φ cf (fun a => v a) p) : AuxNs444 Q v (sym p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  choose H h_step_8519 hH using h7
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and
    (h1.eventually_analyticAt.and (aux_sym_10106.and ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
      (h2.continuousAt.eventually_mem (h3.symm ▸ hp))))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => sym (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', h_step_8519 e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨(hb _ (hm t ht)).2.2.2.2.1, (hb _ (hm t ht)).2.2.2.2.2,
      hQ _ _ (hb _ (hm t ht)).2.2.1⟩⟩
  · exact ((complex_analytic_lem_51 (hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra aux_sym_8036
    refine hcon ⟨s / r, ?_, fun e => aux_sym_8036 ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := aux_eq_lem_6860 e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

end aux_sym_3620.C
