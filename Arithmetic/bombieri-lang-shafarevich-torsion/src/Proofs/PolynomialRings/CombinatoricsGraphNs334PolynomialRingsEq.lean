import Proofs.ComplexAnalytic.CombinatoricsGraphNs334AnalyticCoeffSum
import Proofs.PolynomialRings.CoreArithmeticNs2522MvpolyPoly240

namespace CombinatoricsGraphNs334

open CoreArithmeticNs2522

private theorem CombinatoricsGraphNs712.polynomial_rings_eq_lem_8 {n : ℕ} {z : ℂ} (h : CombinatoricsGraphNs712 n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, hl, rfl⟩ := h
  refine (IsIntegral.multiset_sum fun ζ hζ => ?_).isAlgebraic
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hl ζ hζ)
  exact IsIntegral.of_pow hk (e ▸ isIntegral_one)

theorem System.polynomial_rings_eq_of_card_norm_lem {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    (X : System σ ι S B) {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.IsHasDerivEqZeroPred y)
    (hl : X.Dominates y (y l)) (coeff_ne_zero_of_val_lem : ∃ p ∈ X.cone_2, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    PolynomialRingsNs454 X.cone_2 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨G, h₁, h₂, h₃⟩ := complex_analytic_prop_of_finrank_deriv_lem_2 (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.complexAnalyticDef_118 y f) (by simp [add_comm]) (r := abelianHeightsDef_650 B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.deriv_eventually_of_analytic_lem X.analytic_coeff_sum_eq_lem hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.complex_analytic_ne_zero_of_analytic_lem_2 X.analytic_coeff_sum_eq_lem (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', val_fld_48, h_step_hyp_30254, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' val_fld_48 f‖ ≤ C * ‖(c * d) • (X.value s' val_fld_48 ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' val_fld_48 h_step_hyp_30254) (norm_nonneg _))
    (System.complex_analytic_eventually_of_mvpoly_poly_lem_8 X.analytic_coeff_sum_eq_lem) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := mvpoly_poly_eq_lem_854 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄⟩ := X.mvpoly_poly_coeff_ne_zero_lem_6 ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (abelianHeightsDef_650 B)) h₂
  refine PolynomialRingsNs454.polynomial_rings_prop_of_mvpoly_poly_lem_632 k₁ k₂ (fun d => (k₃ d).polynomial_rings_eq_lem_8) fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (k₄ p hp)
  cases o <;> rfl

end CombinatoricsGraphNs334
