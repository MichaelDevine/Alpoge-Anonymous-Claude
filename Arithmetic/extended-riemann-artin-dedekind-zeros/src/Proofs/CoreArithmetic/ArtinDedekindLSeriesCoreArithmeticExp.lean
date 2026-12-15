module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBlockWittSubspaceLt
public import Proofs.ConvexMeasure.ConvexMeasureNs2206MeasurableEq166
public import Proofs.ConvexMeasure.ConvexMeasureNs2206ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2206IntegrableMeasurableEq
public import Proofs.CoreArithmetic.ConvexMeasureNs2206CoreArithmeticEq

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinDedekindLSeries

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem core_arithmetic_prop_of_exp_card_lem (sh : G → ℕ → ℝ) (h_coeff_eq_hyp_48 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |IsLogPrimeSumLePred4 sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (h_step_hyp_45838 : l < L) (IsConvexMeasureExistsPred82 : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_step_hyp_47498 : ∀ τ, IsConvexMeasureExistsPred66 η' (F τ))
    (matrix_eq_zero_lem_168 : ∀ τ, abs_le_lem_2052 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (h_mem_hyp_3346 : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (h_step_hyp_44884 : ∀ τ, IsConvexMeasureExistsPred66 η' (P τ)) :
    IsLogPrimeSumLtPred2 sh K₀ l F + sumIntegralDef_10 l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      IsLogExpPrimeLePred sh K₀ Z (2 * L) (F + P) (F + P) := by
  have h_le_hyp_4022 : 0 < L := lt_of_le_of_lt hl h_step_hyp_45838
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_hyp_11026 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hPb : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], h_mem_hyp_3346 τ u⟩
  rw [ConvexMeasureNs2206.convex_measure_eq_of_abs_lem_12 sh K₀ Z (2 * L) hη F P F P h_step_hyp_47498 h_step_hyp_44884 h_step_hyp_47498 h_step_hyp_44884 h_step_hyp_11026 hPb h_step_hyp_11026 hPb]
  have hZ' : Real.exp l ≤ Z := (Real.exp_le_exp.2 (by linarith)).trans IsConvexMeasureExistsPred82
  have h_mem_hyp_2840 := ConvexMeasureNs2206.convex_measure_eq_of_exp_lem_2 sh K₀ (U := 2 * L) hη hl (by linarith) hZ' F hF0 hFn hFs h_step_hyp_47498
  have h_step_hyp_12104 := ConvexMeasureNs2206.convex_measure_prop_of_exp_card_lem_12 sh h_coeff_eq_hyp_48 K₀ C hC hη hl h_step_hyp_45838 IsConvexMeasureExistsPred82 F P hF0 hFn hFs h_step_hyp_47498 matrix_eq_zero_lem_168 hP0 h_mem_hyp_3346 hPs
    h_step_hyp_44884
  have h_step_hyp_56518 := ConvexMeasureNs2206.core_arithmetic_eq_zero_lem_628 sh K₀ Z (2 * L) h_step_hyp_45838.le P F
    (fun τ u hu => hPs τ u (Or.inl hu)) (fun τ u hu => hFs τ u (Or.inr hu))
  have h_eq_hyp_7050 := ConvexMeasureNs2206.core_arithmetic_le_lem_1866 sh h_coeff_eq_hyp_48 K₀ Z (2 * L) (by linarith) P hP0
  rw [h_mem_hyp_2840, h_step_hyp_56518]
  linarith

theorem core_arithmetic_prop_of_log_prime_lem_8 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f : G → ℝ → ℝ) :
    IsLogExpPrimeLePred sh K₀ Z U f f =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, Real.log p * ∑ c : G, sh c p * IsLogExpSumLePred2 p c Z U f := by
  simp only [IsLogExpPrimeLePred, IsLogExpSumLePred2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end ArtinDedekindLSeries
