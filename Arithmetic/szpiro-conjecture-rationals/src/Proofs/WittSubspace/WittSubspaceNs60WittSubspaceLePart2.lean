import Proofs.WittSubspace.WittSubspaceNs60Specialize
import Proofs.CombinatoricsGraph.FNormLe1184
import Proofs.WittSubspace.FFinrankLe244
import Proofs.WittSubspace.FAuxLogLe1634
import Proofs.WittSubspace.FAuxFinPlaceIdeal

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F AbcStatement

theorem witt_subspace_le_lem_990 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ logHeightFinrankDef_2 x := by
  have h := finrank_lt_lem_66 F x 1 one_ne_zero
  have h_mem_hyp_2074 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm (1 : 𝓞 F) = 0 := by simp [logNorm]
  rw [h_mem_hyp_2074, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * logHeightFinrankDef_2 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold logHeightFinrankDef_2
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (inf_place_le_lem_18 w _))
  rw [← Finset.sum_mul, inf_place_finrank_le_of_sum_lem_2] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * logHeightFinrankDef_2 x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem witt_subspace_eq_lem_1250 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    artinGaloisDef (Algebra.norm ℤ x) = logNorm x := by
  unfold artinGaloisDef logNorm
  rw [max_eq_right (CombinatoricsGraphNs386.abs_ne_zero_lem_222 x hx)]

theorem finrank_lt_lem_84 : InfPlaceFinrankLogStruct4 := by
  intro F _ _
  refine ⟨discr_abs_le_lem_4, fun x y => ?_⟩
  obtain ⟨hmul, matrix_linear_le_lem_250, hneg, hnn, log_height_le_lem_26, hnorm, -, hint⟩ := combinatorics_graph_eq_lem_1352 F x y
  refine ⟨hmul, matrix_linear_le_lem_250, hneg, hnn, log_height_le_lem_26, witt_subspace_le_lem_990 x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * logHeightFinrankDef_2 (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [artinGaloisDef] using this
    · rw [witt_subspace_eq_lem_1250 x hx]
      exact (hnorm hx).2
  · intro hx
    rw [witt_subspace_eq_lem_1250 x hx, inf_place_log_eq_of_sum_lem_2 x hx]
  · intro L hL
    refine ⟨fun h w => ?_, witt_subspace_le_of_inf_place_exp_lem_12 hL⟩
    have h1 : w (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
      unfold logHeightFinrankDef_2
      rw [Real.exp_log (by positivity)]
      exact (inf_place_le_lem_18 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem witt_subspace_eq_lem_3122 : InfPlaceIdealNormIdealStruct16 := finrank_le_lem_244

end Arithmetic2.V.WittSubspaceNs60
