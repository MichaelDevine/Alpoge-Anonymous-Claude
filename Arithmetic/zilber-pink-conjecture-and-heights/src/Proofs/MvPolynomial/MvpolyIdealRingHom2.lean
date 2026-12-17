module
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Filter Topology

private theorem mvpoly_ring_hom_lem_9 {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (aux_sym_6589 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) (P : MvPolynomial ι ℂ) :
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
    exact hp.mul (aux_sym_6589 c)

private theorem mvpoly_ring_hom_lem_19 {g : ℕ} {ι : Type} (v : ι → (Fin g → ℂ) → ℂ)
    (aux_sym_6589 : ∀ c, AnalyticOnNhd ℂ (v c) Set.univ) :
    (RingHom.ker (MvPolynomial.eval₂Hom
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v)).IsPrime := by
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) v
  refine (Ideal.isPrime_iff).2 ⟨RingHom.ker_ne_top φ, ?_⟩
  intro P Q hPQ
  rw [RingHom.mem_ker, map_mul] at hPQ
  by_contra aux_sym_8036
  rw [not_or, RingHom.mem_ker, RingHom.mem_ker] at aux_sym_8036
  obtain ⟨hP, hQ⟩ := aux_sym_8036
  obtain ⟨z₁, hz₁⟩ : ∃ z, φ P z ≠ 0 := Function.ne_iff.1 hP
  have h_step_14678 := mvpoly_ring_hom_lem_9 v aux_sym_6589 P
  have h_step_43385 := mvpoly_ring_hom_lem_9 v aux_sym_6589 Q
  have h_step_42453 : ∀ᶠ z in 𝓝 z₁, φ P z ≠ 0 :=
    (h_step_14678 z₁ (Set.mem_univ _)).continuousAt.eventually_ne hz₁
  have h_step_52241 : φ Q =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [h_step_42453] with z hz
    have h0 : φ P z * φ Q z = 0 := congrFun hPQ z
    exact (mul_eq_zero.1 h0).resolve_left hz
  have aux_sym_3246 := h_step_43385.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₁) h_step_52241
  exact hQ (funext fun z => aux_sym_3246 (Set.mem_univ z))

theorem aux_lem_4365 : auxDef_11246 := by
  intro hθ g M τ σ ε hτ
  refine mvpoly_ring_hom_lem_19 _ fun c => ?_
  exact (analyticOnNhd_const.mul (hθ g M τ hτ (σ c)))

end aux_sym_5167.aux_sym_6953
