import Mathlib
import Proofs.Convex.ConvexMvpolyPoly5

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private lemma continuous_of_mvpoly_poly_lem_3 {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => aux_sym_7206 R w (δ w)) D := by
  have hsum : (fun w => aux_sym_7206 R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [aux_sym_7206, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma eq_zero_of_complex_eventually_lem_3 {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : complexDef_202 D δ) (hind : mvpolyComplexEventuallyDef_8 u0 a)
    (aux_sym_6647 : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * aux_sym_7206 R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [aux_sym_7206, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra aux_sym_8036
  have hg : ∀ z ∈ D, aux_sym_7206 R z (δ z) = 0 := by
    intro z h_step_11302
    have h_step_25427 : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro aux_sym_398
      apply aux_sym_8036
      intro w hw
      have h_step_9250 : δ =ᶠ[𝓝 z] 0 := aux_sym_398.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h_step_11302 h_step_9250 hw
    by_contra h_step_5611
    have hcont : ContinuousAt (fun w => aux_sym_7206 R w (δ w)) z :=
      (continuous_of_mvpoly_poly_lem_3 R han.continuousOn).continuousAt (hD.mem_nhds h_step_11302)
    obtain ⟨w, ⟨h_step_14157, h_step_41195⟩, h_step_37703⟩ :=
      ((h_step_25427.and_eventually (hcont.eventually_ne h_step_5611)).and_eventually (hD.mem_nhds h_step_11302)).exists
    exact h_step_41195 ((mul_eq_zero.mp (hsplit w h_step_37703)).resolve_left (pow_ne_zero _ h_step_14157))
  apply hR
  apply hind
  filter_upwards [aux_sym_6647] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, aux_sym_7206, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma complex_analytic_of_mvpoly_lem_5 {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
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

theorem aux_lem_28231 : aux_sym_10678 := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind aux_sym_6647 => eq_zero_of_complex_eventually_lem_3 D δ a u0 hD hc han hN hind aux_sym_6647,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v aux_sym_6589 => complex_analytic_of_mvpoly_lem_5 (ha v aux_sym_6589) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end aux_sym_9078.aux_sym_5475
