import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs180

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem witt_subspace_le_of_fin_place_lem_82 {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem witt_subspace_le_of_fin_place_lem_108 {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end WittSubspaceNs180

open WittSubspaceNs180 in
theorem witt_subspace_eq_lem_2536 : WittSubspaceNs180 := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := coreArithmeticDef_724 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := finPlaceMatrixDef M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact witt_subspace_le_of_fin_place_lem_82 (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact witt_subspace_le_of_fin_place_lem_108 (ha w l)
  · rintro a b ⟨h_step_hyp_25766, hao⟩ ⟨h_step_hyp_6868, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact witt_subspace_le_of_fin_place_lem_82 (h_step_hyp_25766 w hw l) (h_step_hyp_6868 w hw l)
    · rw [Pi.add_apply]
      exact witt_subspace_le_of_fin_place_lem_82 (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_step_hyp_25766, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact witt_subspace_le_of_fin_place_lem_108 (h_step_hyp_25766 w hw l)
    · rw [Pi.neg_apply]
      exact witt_subspace_le_of_fin_place_lem_108 (hao w hw k)

end Arithmetic2.FixedDegree
