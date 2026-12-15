import Proofs.MatrixLinear.CoreArithmeticNs3740NormEqZero
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740DetAbsLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
namespace PureShimura.CoreArithmeticNs3740
open Matrix
theorem matrix_linear_eq_lem_7560 : MatrixLinearNs822 := by
  intro m
  refine ⟨(m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2), ?_⟩
  intro Q A U B hQ val_fld_2980 h_mem_hyp_2074 hU
  classical
  obtain ⟨b, h_subset_hyp_30, h_eq_hyp_8328, hli⟩ := exists_linearIndependent ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' U)
  have : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ m * m := by
    have := hli.fintype_card_le_finrank
    rwa [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at this
  have hex : ∀ k : b, ∃ u, u ∈ U ∧ MatrixLinearNs2372.matrixMatrixDef_80 u = k.1 := fun k => h_subset_hyp_30 k.2
  choose w h_mem_hyp_2694 hwk using hex
  have h_lin_indep_hyp_58 : LinearIndependent ℝ (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) := by
    have e : (fun k : b => (w k).map (Int.cast : ℤ → ℝ)) = ((↑) : b → CoreArithmeticNs1920 m ℝ) := funext fun k => hwk k
    rw [e]; exact hli
  have h_submodule_mem_hyp_6 : A ∈ Submodule.span ℝ (Set.range ((↑) : b → CoreArithmeticNs1920 m ℝ)) := by
    rw [Subtype.range_coe, h_eq_hyp_8328]; exact h_mem_hyp_2074
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h_submodule_mem_hyp_6
  have hA : ∑ k, t k • (w k).map (Int.cast : ℤ → ℝ) = A := by
    rw [← ht]; apply Finset.sum_congr rfl; intro k _; rw [← hwk k]; rfl
  obtain ⟨D, hD0, h_step_hyp_52604, hfin⟩ := abs_ne_zero_of_lin_indep_matrix_lem Q A hQ val_fld_2980 B w t hA h_lin_indep_hyp_58
    (fun k => (hU _ (h_mem_hyp_2694 k)).1) (fun k l => (hU _ (h_mem_hyp_2694 k)).2.1 _ (h_mem_hyp_2694 l)) (fun k => (hU _ (h_mem_hyp_2694 k)).2.2)
  obtain ⟨hb1, hb2⟩ := matrix_linear_le_lem_760 m B (Fintype.card b) hcard
  refine ⟨D.natAbs, Int.natAbs_pos.mpr hD0, ?_, fun i j => ?_⟩
  · have h := h_step_hyp_52604
    rw [← Int.natCast_natAbs] at h
    exact le_trans (by exact_mod_cast h) hb1
  · obtain ⟨hint, hσ⟩ := hfin i j
    have hdc : ((D.natAbs : ℕ) : ℂ) = (D : ℂ) ∨ ((D.natAbs : ℕ) : ℂ) = -(D : ℂ) := by
      rcases Int.natAbs_eq D with h | h
      · left; rw [← Int.cast_natCast, ← h]
      · right
        have h' : ((D.natAbs : ℕ) : ℤ) = -D := by omega
        rw [← Int.cast_natCast, h', Int.cast_neg]
    have matrix_linear_eq_lem_5150 : Real.exp (((((m * m).factorial * (m * m + 1) ^ ((m * m + 1) + 3) + (2 * (m * m + 1) + 2) : ℕ)) : ℝ) *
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
        rw [hn, matrix_linear_eq_lem_5150]
        exact le_trans (hσ σ).1 (by exact_mod_cast hb2)
    exact ⟨hz, fun σ => (hσ σ).2⟩
end PureShimura.CoreArithmeticNs3740
