import Proofs.ComplexAnalytic.CombinatoricsGraphNs334ComplexAnalyticFinrank
import Proofs.ComplexAnalytic.SystemComplexAnalytic118
import Proofs.MatrixLinear.CombinatoricsGraphNs334MatrixLinearExists
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334MatrixLinearEq

namespace CombinatoricsGraphNs334

theorem System.analytic_coeff_sum_eq_lem {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.combinatorics_graph_exists_lem_66 s i).choose_spec.1.analytic_coeff_sum_eq_lem X.isOpen ξ hξ

theorem complex_analytic_eq_lem_896 : IsMvpolyPolyCoeffExistsPred38 := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.witt_subspace_exists_lem_6 X.analytic_coeff_sum_eq_lem hf
  obtain ⟨G, h₁, h₂, h₃⟩ := complex_analytic_prop_of_finrank_deriv_lem_4 (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := abelianHeightsDef_650 B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.convex_measure_exists_lem_112 X.analytic_coeff_sum_eq_lem hy hf) (System.complex_analytic_ne_zero_of_analytic_lem X.analytic_coeff_sum_eq_lem hf) hC
    (System.complex_analytic_eventually_of_mvpoly_poly_lem_8 X.analytic_coeff_sum_eq_lem) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := mvpoly_poly_eq_lem_854 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem complex_analytic_eq_lem_84 : IsLogHeightFinrankCardNeZeroPred := card_le_lem_950 complex_analytic_eq_lem_896

end CombinatoricsGraphNs334
