module
public import Proofs.WittSubspace.HeightsInfPlaceFin

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
open NumberField Height Module

namespace WittSubspaceNs938

theorem witt_subspace_lt_lem_4 {K : Type} [Field K] {ι : Type} [Finite ι] (v : AbsoluteValue K ℝ) {x : ι → K}
    (hx : x ≠ 0) : 0 < ⨆ i, v (x i) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (v.pos hj) (Finite.le_ciSup_of_le j le_rfl)

theorem inf_place_sum_mem_of_fin_place_log_height_lem {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : x ≠ 0) : logHeight x = ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (x i)) +
      ∑ᶠ w : FinitePlace K, Real.log (⨆ i, w (x i)) := by
  have h_mem_hyp_368 : ∀ v : InfinitePlace K, 0 < ⨆ i, v (x i) := fun v => witt_subspace_lt_lem_4 v.1 hx
  have hfin : ∀ w : FinitePlace K, 0 < ⨆ i, w (x i) := fun w => witt_subspace_lt_lem_4 w.1 hx
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (h_mem_hyp_368 v) _).ne'
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun v _ => (pow_pos (h_mem_hyp_368 v) _).ne', Real.log_finprod hfin]
  simp [Real.log_pow]

end WittSubspaceNs938

open WittSubspaceNs938 in
theorem witt_subspace_ne_zero_lem_244 : WittSubspaceNs938 := by
  intro hA hF F L _ _ _ _ _ ι _ x
  by_cases hx : x = 0
  · subst hx
    simp
  have hy : (fun i => algebraMap F L (x i)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact (algebraMap F L).injective (by simpa using congrFun h i)
  rw [inf_place_sum_mem_of_fin_place_log_height_lem hy, inf_place_sum_mem_of_fin_place_log_height_lem hx, hF F L x hx, mul_add,
    ← hA F L fun v => Real.log (⨆ i, v (x i))]
  simp [InfinitePlace.comap_apply]

end Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
