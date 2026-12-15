module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

namespace PlacedTensorLiouville.ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem convex_measure_prop_lem_1094 (x : Fin n → M.W) (i : Fin n) :
    (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
  ext; simp [matrix_sum_iff_lem_12, Finset.sum_apply]

theorem sum_le_of_mono_lem (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (sum_eq_of_has_deriv_lem U).map T ≤ sum_eq_of_has_deriv_lem U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 U _).2 fun i => ?_
  rw [convex_measure_prop_lem_1094]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact Submodule.smul_mem _ _ (hU hj ((matrix_linear_iff_lem_502 U x).1 hx j))
  · rw [hT i j hj, zero_smul]; exact Submodule.zero_mem _

theorem matrix_linear_eq_of_mono_lem_6 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (sum_eq_of_has_deriv_lem U).tensorLiouvilleDef_10 T = sum_eq_of_has_deriv_lem U := by
  refine le_antisymm (fun x hx => (matrix_linear_iff_lem_502 U x).2 fun i => ?_)
    fun x hx => sum_le_of_mono_lem hU hT ⟨x, hx, rfl⟩
  have hy := (matrix_linear_iff_lem_502 U _).1 hx
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi := hy i
    rw [convex_measure_prop_lem_1094, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hr : ∑ j ∈ Finset.univ.erase i, T i j • (fun _ : Unit => x j) ∈ (U i).1 := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
      · rw [hT i j h, zero_smul]; exact Submodule.zero_mem _
    have hs := (Submodule.add_mem_iff_left _ hr).1 hi
    simpa [smul_smul, hd i] using Submodule.smul_mem _ (T i i)⁻¹ hs

end PlacedTensorLiouville.ConvexMeasureNs2026
