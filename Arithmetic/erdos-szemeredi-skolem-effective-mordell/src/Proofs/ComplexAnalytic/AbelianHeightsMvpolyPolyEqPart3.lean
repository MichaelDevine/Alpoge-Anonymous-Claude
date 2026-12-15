module
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Filter Topology

private theorem mvpoly_poly_eq_lem_1938 {g M : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ)
    (hθ : ∀ (c : CoreArithmeticNs3768 g M) (z w : Fin g → ℂ),
      Differentiable ℂ fun t : ℂ => matrixDef_362 M τ (z + t • w) c)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z w : Fin g → ℂ) :
    Differentiable ℂ fun t : ℂ =>
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => matrixDef_362 M τ z c) P (z + t • w) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add, Pi.add_apply]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, Pi.mul_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hp.mul (hθ n z w)

public theorem complex_analytic_eq_lem_620 : IsPolynomialRingsEqPred776 := by
  intro hθ g M L _ i τ hτ
  set φ := MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => matrixDef_362 M τ z c) with hφ
  have h_step_hyp_45128 : ∀ (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z w : Fin g → ℂ),
      Differentiable ℂ fun t : ℂ => φ P (z + t • w) :=
    mvpoly_poly_eq_lem_1938 i τ (fun c z w => hθ g M τ hτ c z w)
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (CoreArithmeticNs3768 g M) L) ∈ mvpolyPolyIdealDef_176 L i τ M := by
      rw [htop]; exact Submodule.mem_top
    have h2 : φ 1 = 0 := RingHom.mem_ker.mp h1
    have h3 := congrFun h2 0
    simp at h3
  · intro P Q hPQ
    have hPQ' : φ P * φ Q = 0 := by
      rw [← map_mul]; exact RingHom.mem_ker.mp hPQ
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hP, hQ⟩ := hcon
    have hP' : φ P ≠ 0 := fun h => hP (RingHom.mem_ker.mpr h)
    have hQ' : φ Q ≠ 0 := fun h => hQ (RingHom.mem_ker.mpr h)
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hP'
    obtain ⟨z₁, hz₁⟩ := Function.ne_iff.mp hQ'
    set p : ℂ → ℂ := fun t => φ P (z₀ + t • (z₁ - z₀)) with hp
    set q : ℂ → ℂ := fun t => φ Q (z₀ + t • (z₁ - z₀)) with hq
    have hpd : Differentiable ℂ p := h_step_hyp_45128 P z₀ (z₁ - z₀)
    have h_step_hyp_9328 : Differentiable ℂ q := h_step_hyp_45128 Q z₀ (z₁ - z₀)
    have hp0 : p 0 ≠ 0 := by simpa [hp] using hz₀
    have polynomial_rings_eq_lem_774 : q 1 ≠ 0 := by simpa [hq] using hz₁
    have hpq : ∀ t, p t * q t = 0 := fun t => by
      have := congrFun hPQ' (z₀ + t • (z₁ - z₀))
      simpa [hp, hq] using this
    have h_step_hyp_47996 : ∀ᶠ t in 𝓝 (0 : ℂ), p t ≠ 0 :=
      hpd.continuous.continuousAt.eventually_ne hp0
    have h_step_hyp_42832 : q =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [h_step_hyp_47996] with t ht
      exact (mul_eq_zero.mp (hpq t)).resolve_left ht
    have han : AnalyticOnNhd ℂ q Set.univ := fun t _ => h_step_hyp_9328.analyticAt t
    have witt_subspace_eq_zero_lem_174 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) h_step_hyp_42832
    exact polynomial_rings_eq_lem_774 (witt_subspace_eq_zero_lem_174 (Set.mem_univ 1))

end Arithmetic2.AbelianHeights
