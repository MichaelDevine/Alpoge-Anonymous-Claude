module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Filter Topology

private theorem mvpoly_poly_analytic_prop_lem {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (core_arithmetic_eq_lem_15176 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v P)
      Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂Hom_C]
    exact analyticOnNhd_const
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (core_arithmetic_eq_lem_15176 c)

private theorem mvpoly_poly_prop_of_analytic_lem {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (core_arithmetic_eq_lem_15176 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra coeff_ne_zero_of_val_lem
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at coeff_ne_zero_of_val_lem
  obtain ⟨hP, hQ⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have h_eq_hyp_2550 := mvpoly_poly_analytic_prop_lem v core_arithmetic_eq_lem_15176 P
  have h_eq_hyp_7572 := mvpoly_poly_analytic_prop_lem v core_arithmetic_eq_lem_15176 Q
  have h_step_hyp_47996 : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (h_eq_hyp_2550 z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have h_step_hyp_59024 : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [h_step_hyp_47996] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have core_arithmetic_eq_lem_7230 := h_eq_hyp_7572.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) h_step_hyp_59024
  exact hQ (funext fun z => core_arithmetic_eq_lem_7230 (Set.mem_univ z))

theorem complex_analytic_eq_lem_132 : IsMatrixLinearEqPred1578 := by
  intro hθ g M τ σ ε hτ
  refine mvpoly_poly_prop_of_analytic_lem _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end Arithmetic2.AbelianHeights
