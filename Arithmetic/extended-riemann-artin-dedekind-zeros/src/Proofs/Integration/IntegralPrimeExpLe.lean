module

public import Proofs.Measure.MeasurableMeasureIntegral99
public import Proofs.Measure.MeasurableMeasureIntegrable124
public import Proofs.Measure.MeasureIntegralPrimeEq3
public import Proofs.Measure.MeasurableMeasureIntegral72
public import Proofs.Integration.IntegralExpLogEqZero

@[expose] public section

noncomputable section

open scoped BigOperators

namespace aux_sym_10207

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem integral_exp_le_lem_3 (sh : G → ℕ → ℝ) (h_step_45126 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |primeLogFinsetDef_2 sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (h_step_40477 : l < L) (aux_sym_5944 : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_step_41998 : ∀ τ, auxDef_6286 η' (F τ))
    (aux_sym_5952 : ∀ τ, aux_sym_9103 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (h_step_43576 : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (h_step_39623 : ∀ τ, auxDef_6286 η' (P τ)) :
    integralPrimeLogDef_2 sh K₀ l F + integralSumDef_3 l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      integralPrimeExpDef_2 sh K₀ Z (2 * L) (F + P) (F + P) := by
  have h_step_14704 : 0 < L := lt_of_le_of_lt hl h_step_40477
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_step_9688 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hPb : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], h_step_43576 τ u⟩
  rw [AuxNs6807.aux_lem_17289 sh K₀ Z (2 * L) hη F P F P h_step_41998 h_step_39623 h_step_41998 h_step_39623 h_step_9688 hPb h_step_9688 hPb]
  have hZ' : Real.exp l ≤ Z := (Real.exp_le_exp.2 (by linarith)).trans aux_sym_5944
  have h_step_36822 := AuxNs6807.eq_of_exp_lem sh K₀ (U := 2 * L) hη hl (by linarith) hZ' F hF0 hFn hFs h_step_41998
  have h_step_10666 := AuxNs6807.integral_exp_le_lem_14 sh h_step_45126 K₀ C hC hη hl h_step_40477 aux_sym_5944 F P hF0 hFn hFs h_step_41998 aux_sym_5952 hP0 h_step_43576 hPs
    h_step_39623
  have h_step_50015 := AuxNs6807.aux_eq_zero_lem_1306 sh K₀ Z (2 * L) h_step_40477.le P F
    (fun τ u hu => hPs τ u (Or.inl hu)) (fun τ u hu => hFs τ u (Or.inr hu))
  have h_step_40482 := AuxNs6807.aux_le_lem_2787 sh h_step_45126 K₀ Z (2 * L) (by linarith) P hP0
  rw [h_step_36822, h_step_50015]
  linarith

theorem prime_log_lt_lem_2 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f : G → ℝ → ℝ) :
    integralPrimeExpDef_2 sh K₀ Z U f f =
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, Real.log p * ∑ c : G, sh c p * integralExpLogDef p c Z U f := by
  simp only [integralPrimeExpDef_2, integralExpLogDef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end aux_sym_10207
