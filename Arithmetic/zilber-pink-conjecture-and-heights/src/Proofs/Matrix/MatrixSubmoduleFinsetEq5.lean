module

public import Proofs.Measure.MeasurePolySubmodule2

@[expose] public section

namespace aux_sym_4249.aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit}
  {T : Matrix (Fin n) (Fin n) K}

private theorem aux_sym_6984 (x : Fin n → M.W) (i : Fin n) :
    (fun _ : Unit => aux_sym_47 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
  ext; simp [aux_sym_9294, Finset.sum_apply]

theorem aux_le_lem_9292 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) :
    (aux_sym_3244 U).map T ≤ aux_sym_3244 U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 U _).2 fun i => ?_
  rw [aux_sym_6984]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases le_or_gt j i with hj | hj
  · exact Submodule.smul_mem _ _ (hU hj ((aux_iff_lem_857 U x).1 hx j))
  · rw [hT i j hj, zero_smul]; exact Submodule.zero_mem _

theorem aux_eq_lem_8513 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (aux_sym_3244 U).aux_sym_254 T = aux_sym_3244 U := by
  refine le_antisymm (fun x hx => (aux_iff_lem_857 U x).2 fun i => ?_)
    fun x hx => aux_le_lem_9292 hU hT ⟨x, hx, rfl⟩
  have hy := (aux_iff_lem_857 U _).1 hx
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi := hy i
    rw [aux_sym_6984, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hr : ∑ j ∈ Finset.univ.erase i, T i j • (fun _ : Unit => x j) ∈ (U i).1 := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
      · rw [hT i j h, zero_smul]; exact Submodule.zero_mem _
    have hs := (Submodule.add_mem_iff_left _ hr).1 hi
    simpa [smul_smul, hd i] using Submodule.smul_mem _ (T i i)⁻¹ hs

end aux_sym_4249.aux_sym_10033
