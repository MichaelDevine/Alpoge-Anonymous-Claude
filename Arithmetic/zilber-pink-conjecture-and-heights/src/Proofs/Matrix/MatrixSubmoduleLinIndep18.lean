import Proofs.Polynomial.PolyMatrixDetEqZero4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyMatrixDet206
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_10278
open Matrix
theorem aux_lem_17715 : AuxNs2074 := by
  intro m
  refine ⟨(m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2), ?_⟩
  intro Q A U B hQ aux_sym_5044 h_step_26873 hU
  classical
  obtain ⟨b, h_step_5851, h_step_47815, hli⟩ := exists_linearIndependent ℝ (aux_sym_9078.matrixDef_73 '' U)
  have : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ m * m := by
    have := hli.fintype_card_le_finrank
    rwa [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at this
  have hex : ∀ k : b, ∃ u, u ∈ U ∧ aux_sym_9078.matrixDef_73 u = k.1 := fun k => h_step_5851 k.2
  choose w h_step_34755 hwk using hex
  have h_step_21558 : LinearIndependent ℝ (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) := by
    have e : (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) = ((↑) : b → aux_sym_5046 m ℝ) := funext fun k => hwk k
    rw [e]; exact hli
  have h_step_8509 : A ∈ Submodule.span ℝ (Set.range ((↑) : b → aux_sym_5046 m ℝ)) := by
    rw [Subtype.range_coe, h_step_47815]; exact h_step_26873
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h_step_8509
  have hA : ∑ k, t k • (w k).map (Int.cast : ℤ → ℝ) = A := by
    rw [← ht]; apply Finset.sum_congr rfl; intro k _; rw [← hwk k]; rfl
  obtain ⟨D, hD0, h_step_46571, hfin⟩ := ring_hom_complex_ne_zero_of_matrix_lem Q A hQ aux_sym_5044 B w t hA h_step_21558
    (fun k => (hU _ (h_step_34755 k)).1) (fun k l => (hU _ (h_step_34755 k)).2.1 _ (h_step_34755 l)) (fun k => (hU _ (h_step_34755 k)).2.2)
  obtain ⟨hb1, hb2⟩ := aux_le_lem_3236 m B (Fintype.card b) hcard
  refine ⟨D.natAbs, Int.natAbs_pos.mpr hD0, ?_, fun i j => ?_⟩
  · have h := h_step_46571
    rw [← Int.natCast_natAbs] at h
    exact le_trans (by exact_mod_cast h) hb1
  · obtain ⟨hint, hσ⟩ := hfin i j
    have hdc : ((D.natAbs : ℕ) : ℂ) = (D : ℂ) ∨ ((D.natAbs : ℕ) : ℂ) = -(D : ℂ) := by
      rcases Int.natAbs_eq D with h | h
      · left; rw [← Int.cast_natCast, ← h]
      · right
        have h' : ((D.natAbs : ℕ) : ℤ) = -D := by omega
        rw [← Int.cast_natCast, h', Int.cast_neg]
    have aux_sym_4200 : Real.exp (((((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2) : ℕ)) : ℝ) *
        Real.log ((B : ℝ) + 2)) = (((B + 2) ^ ((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2)) : ℕ) : ℝ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]; push_cast; ring
    have hz : IsIntegral ℤ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ))) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ)))‖ ≤
          Real.exp (((((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2) : ℕ)) : ℝ) *
            Real.log ((B : ℝ) + 2)) := by
      refine ⟨?_, fun σ => ?_⟩
      · rcases hdc with h | h
        · rw [h]; exact hint
        · rw [h, neg_mul]; exact hint.neg
      · have hn : ‖σ (((D.natAbs : ℕ) : ℂ) * (Complex.I * (A i j : ℂ)))‖ =
            ‖σ ((D : ℂ) * (Complex.I * (A i j : ℂ)))‖ := by
          rcases hdc with h | h
          · rw [h]
          · rw [h, neg_mul, map_neg, norm_neg]
        rw [hn, aux_sym_4200]
        exact le_trans (hσ σ).1 (by exact_mod_cast hb2)
    exact ⟨hz, fun σ => (hσ σ).2⟩
end aux_sym_6671.aux_sym_10278
