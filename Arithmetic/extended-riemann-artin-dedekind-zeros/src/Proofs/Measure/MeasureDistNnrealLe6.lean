module

public import Proofs.Measure.MeasureDistLogNeZero3
public import Proofs.Measure.MeasureDistNnrealLe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureDistNs17

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem dist_le_lem_73 {w : aux_sym_9833.AuxNs1686} (x y : w.A.M.F) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0]

theorem aux_lem_16242 {Γ Δ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc fun o => f (Z o) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, ?_⟩
  intro x y hxy
  exact congrArg f (hI hxy)

theorem aux_lem_24822 {Γ Δ : Type} (Z : aux_sym_1797 → Γ) (f : Γ → Δ) : auxDef_10189 (fun o => f (Z o)) Z :=
  fun o o' h => by simp only [h]

theorem of_nnreal_lem_407 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) (f : Γ → Δ) (t : ℝ≥0) :
    aux_sym_34 Z (t • aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o)) :=
  (aux_lem_5172 Z).1.smul t _ (aux_sym_34.mono (aux_sym_9660 (aux_lem_16242 h f)) (aux_lem_24822 Z f))

theorem sum_le_lem_108 {k : ℕ} (δ n : Fin (k + 1) → ℝ) {σ' ε T lo : ℝ} (hσ : 0 ≤ σ') (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (h_step_54627 : 0 ≤ lo) (hlo : 4 * lo ≤ k * σ') (h1 : ∀ u : Fin k, δ u.castSucc = 1 + 3 * σ' * ε)
    (h2 : δ (Fin.last k) = 1 + 4 * lo * ε) (hn1 : ∀ u : Fin k, n u.castSucc ≤ δ u.castSucc + 2 * σ' * T)
    (hn2 : n (Fin.last k) ≤ δ (Fin.last k) + 2 * lo * T) :
    ∑ u, δ u ≤ ((k + 1 : ℕ) : ℝ) + 4 * k * σ' * ε ∧ ∑ u, n u ≤ ∑ u, δ u + 3 * k * σ' * T := by
  have h_step_18751 : ∑ u, δ u = k * (1 + 3 * σ' * ε) + (1 + 4 * lo * ε) := by
    rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have en : ∑ u, n u ≤ ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) + (δ (Fin.last k) + 2 * lo * T) := by
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun u _ => hn1 u) hn2
  have h_step_22491 : ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) = k * (1 + 3 * σ' * ε) + k * (2 * σ' * T) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h_step_20284 : 4 * lo * ε ≤ k * σ' * ε := mul_le_mul_of_nonneg_right hlo hε
  have h_step_5477 : 2 * lo * T ≤ k * σ' * T := by nlinarith
  push_cast
  constructor
  · rw [h_step_18751]; nlinarith
  · rw [h_step_22491, h2] at en
    rw [h_step_18751]
    nlinarith

end aux_sym_10207.AuxNs124.MeasureDistNs17
