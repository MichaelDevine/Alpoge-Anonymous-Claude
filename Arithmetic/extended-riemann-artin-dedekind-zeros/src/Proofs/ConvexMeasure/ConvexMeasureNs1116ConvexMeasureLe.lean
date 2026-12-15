module

public import Proofs.ConvexMeasure.ConvexMeasureNs196ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1394ConvexMeasureInj

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1116

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_908 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (x y : w.A.M.F) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0]

theorem convex_measure_eq_lem_3646 {Γ Δ : Type} {Z : towerBound → Γ} (h : Loc Z) (f : Γ → Δ) : Loc fun o => f (Z o) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, ?_⟩
  intro x y hxy
  exact congrArg f (hI hxy)

theorem convex_measure_exists_lem_434 {Γ Δ : Type} (Z : towerBound → Γ) (f : Γ → Δ) : IsConvexMeasureEqPred184 (fun o => f (Z o)) Z :=
  fun o o' h => by simp only [h]

theorem convex_measure_eq_lem_6390 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ : Type} {Z : towerBound → Γ} (h : Loc Z) (f : Γ → Δ) (t : ℝ≥0) :
    ConvexMeasureConeNs2 Z (t • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => f (Z o)) :=
  (closed_abs_eq_lem_2 Z).1.smul t _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (convex_measure_eq_lem_3646 h f)) (convex_measure_exists_lem_434 Z f))

theorem sum_le_lem_384 {k : ℕ} (δ n : Fin (k + 1) → ℝ) {σ' ε T lo : ℝ} (hσ : 0 ≤ σ') (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (h_le_hyp_15048 : 0 ≤ lo) (hlo : 4 * lo ≤ k * σ') (h1 : ∀ u : Fin k, δ u.castSucc = 1 + 3 * σ' * ε)
    (h2 : δ (Fin.last k) = 1 + 4 * lo * ε) (hn1 : ∀ u : Fin k, n u.castSucc ≤ δ u.castSucc + 2 * σ' * T)
    (hn2 : n (Fin.last k) ≤ δ (Fin.last k) + 2 * lo * T) :
    ∑ u, δ u ≤ ((k + 1 : ℕ) : ℝ) + 4 * k * σ' * ε ∧ ∑ u, n u ≤ ∑ u, δ u + 3 * k * σ' * T := by
  have h_step_hyp_21206 : ∑ u, δ u = k * (1 + 3 * σ' * ε) + (1 + 4 * lo * ε) := by
    rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have en : ∑ u, n u ≤ ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) + (δ (Fin.last k) + 2 * lo * T) := by
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun u _ => hn1 u) hn2
  have h_sum_hyp_114 : ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) = k * (1 + 3 * σ' * ε) + k * (2 * σ' * T) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h_le_hyp_5652 : 4 * lo * ε ≤ k * σ' * ε := mul_le_mul_of_nonneg_right hlo hε
  have h_le_hyp_1474 : 2 * lo * T ≤ k * σ' * T := by nlinarith
  push_cast
  constructor
  · rw [h_step_hyp_21206]; nlinarith
  · rw [h_sum_hyp_114, h2] at en
    rw [h_step_hyp_21206]
    nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1116
