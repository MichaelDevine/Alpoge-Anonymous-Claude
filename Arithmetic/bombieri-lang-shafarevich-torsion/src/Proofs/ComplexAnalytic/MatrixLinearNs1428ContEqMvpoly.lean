import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticNs160

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma cont_eq_of_mvpoly_poly_lem_12 {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => zmodDef_250 R w (δ w)) D := by
  have hsum : (fun w => zmodDef_250 R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [zmodDef_250, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma complex_analytic_eq_zero_of_analytic_lem_2 {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : IsMatrixLinearEqPred582 D δ) (hind : IsMvpolyPolyEventuallyPred6 u0 a)
    (witt_subspace_eq_zero_lem_174 : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * zmodDef_250 R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [zmodDef_250, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra coeff_ne_zero_of_val_lem
  have hg : ∀ z ∈ D, zmodDef_250 R z (δ z) = 0 := by
    intro z h_step_hyp_12788
    have h_frequently_hyp : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro matrix_linear_eq_of_mvpoly_poly_lem_12
      apply coeff_ne_zero_of_val_lem
      intro w hw
      have h_step_hyp_10522 : δ =ᶠ[𝓝 z] 0 := matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h_step_hyp_12788 h_step_hyp_10522 hw
    by_contra h_ne_zero_hyp_186
    have hcont : ContinuousAt (fun w => zmodDef_250 R w (δ w)) z :=
      (cont_eq_of_mvpoly_poly_lem_12 R han.continuousOn).continuousAt (hD.mem_nhds h_step_hyp_12788)
    obtain ⟨w, ⟨h_step_hyp_16040, h_step_hyp_46626⟩, h_mem_hyp_2902⟩ :=
      ((h_frequently_hyp.and_eventually (hcont.eventually_ne h_ne_zero_hyp_186)).and_eventually (hD.mem_nhds h_step_hyp_12788)).exists
    exact h_step_hyp_46626 ((mul_eq_zero.mp (hsplit w h_mem_hyp_2902)).resolve_left (pow_ne_zero _ h_step_hyp_16040))
  apply hR
  apply hind
  filter_upwards [witt_subspace_eq_zero_lem_174] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, zmodDef_250, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma matrix_linear_eq_of_mvpoly_poly_lem_110 {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (P : MvPolynomial d ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (a w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)

theorem core_arithmetic_eq_lem_21844 : WittSubspaceWeightNs10 := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind witt_subspace_eq_zero_lem_174 => complex_analytic_eq_zero_of_analytic_lem_2 D δ a u0 hD hc han hN hind witt_subspace_eq_zero_lem_174,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_of_mvpoly_poly_lem_110 (ha v core_arithmetic_eq_lem_15176) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end MatrixLinearNs2372.MatrixLinearNs1428
