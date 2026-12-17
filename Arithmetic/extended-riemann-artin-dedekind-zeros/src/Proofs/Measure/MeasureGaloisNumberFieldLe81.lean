module

public import Proofs.Measure.MeasureGaloisNumberFieldEq87

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5495
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_le_lem_326 (E : AuxNs3964 L) {r q : ℕ} (σ : ℕ → ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q)
    (V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    {δ : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ : ∀ j < r, dist (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) (aux_sym_9505 E.w.W (auxDef_7257 E (j + 1) V)) ≤ δ) :
    dist (E.finsetDef_11 σ r X) (finsetDef_137 E σ V) ≤ E.A * δ := by
  unfold AuxNs3964.finsetDef_11 finsetDef_137
  refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X))
          ((σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (auxDef_7257 E (j + 1) V))
      ≤ ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [aux_sym_10020.dist_eq_of_nnreal_lem, hΔ]
        exact mul_le_mul_of_nonneg_left (hδ j (Finset.mem_range.1 hj)) (sub_nonneg.2 (hσ (Nat.le_succ j)))
    _ = (σ 0 - σ r) * δ := by
        rw [← Finset.sum_mul, Finset.range_eq_Ico, finset_sum_eq_lem_152 σ (Nat.zero_le r)]
    _ ≤ E.A * δ := by
        rw [h0 r le_rfl, sub_zero]
        exact mul_le_mul_of_nonneg_right (hA 0) aux_sym_6035

theorem log_sqrt_le_of_dist_lem (E : AuxNs3964 L) {r q : ℕ} (σ : ℕ → ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q)
    (V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    (hU : AuxNs2909 V) {δ : ℝ} (aux_sym_6035 : 0 ≤ δ)
    (hδ : ∀ j < r, dist (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) (aux_sym_9505 E.w.W (auxDef_7257 E (j + 1) V)) ≤ δ) :
    aux_sym_2804 (E.finsetDef_11 σ r X) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 +
        E.A * δ * (2 * Real.sqrt (Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2) +
          E.A * δ) := by
  set B := Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 with hB
  have hC := log_finset_le_lem E σ hσ h0 hU
  have hd := dist_le_lem_326 E σ X V hσ h0 hA aux_sym_6035 hδ
  have aux_sym_1930 : 0 ≤ aux_sym_2804 (finsetDef_137 E σ V) := dist_nonneg
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hC
  have hs : aux_sym_2804 (finsetDef_137 E σ V) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hC
  have ht : aux_sym_2804 (E.finsetDef_11 σ r X) ≤ Real.sqrt B + E.A * δ := by
    have := dist_triangle (E.finsetDef_11 σ r X) (finsetDef_137 E σ V) 0
    unfold aux_sym_2804
    linarith [show dist (finsetDef_137 E σ V) 0 = aux_sym_2804 (finsetDef_137 E σ V) from rfl]
  have hP0 : 0 ≤ aux_sym_2804 (E.finsetDef_11 σ r X) := dist_nonneg
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have h_step_32836 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg E.A.2 aux_sym_6035
  calc aux_sym_2804 (E.finsetDef_11 σ r X) ^ 2 ≤ (Real.sqrt B + E.A * δ) ^ 2 := pow_le_pow_left₀ hP0 ht 2
    _ = B + E.A * δ * (2 * Real.sqrt B + E.A * δ) := by rw [add_sq, hsq]; ring

end aux_sym_10207.AuxNs3964.AuxNs5495

end
