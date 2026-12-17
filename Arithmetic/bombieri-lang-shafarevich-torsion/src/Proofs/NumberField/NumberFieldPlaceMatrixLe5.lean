import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs1205

variable {F : Type} [Field F] [NumberField F]

theorem zero_le_one' (w : FinitePlace F) : w (0 : F) ≤ 1 := by
  rw [map_zero]; exact zero_le_one

theorem le_of_place_lem_80 {w : FinitePlace F} {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (FinitePlace.add_le w x y).trans (max_le hx hy)

theorem le_of_place_lem_104 {w : FinitePlace F} {x : F} (hx : w x ≤ 1) : w (-x) ≤ 1 := by
  rwa [map_neg_eq_map]

end AuxNs1205

open AuxNs1205 in
theorem aux_lem_23608 : AuxNs1205 := by
  intro F ι _ _ _ _ n M Φ T
  refine ⟨⟨{ carrier := auxDef_3356 M Φ, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ },
      rfl⟩,
    ⟨{ carrier := placeMatrixFinsetDef_2 M Φ T, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }, rfl⟩⟩
  · intro a b ha hb w l
    rw [mulVec_add, Pi.add_apply]
    exact le_of_place_lem_80 (ha w l) (hb w l)
  · intro w l
    rw [mulVec_zero, Pi.zero_apply]
    exact zero_le_one' w
  · intro a ha w l
    rw [mulVec_neg, Pi.neg_apply]
    exact le_of_place_lem_104 (ha w l)
  · rintro a b ⟨h_step_22780, hao⟩ ⟨h_step_6004, hbo⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_add, Pi.add_apply]
      exact le_of_place_lem_80 (h_step_22780 w hw l) (h_step_6004 w hw l)
    · rw [Pi.add_apply]
      exact le_of_place_lem_80 (hao w hw k) (hbo w hw k)
  · refine ⟨fun w _ l => ?_, fun w _ k => ?_⟩
    · rw [mulVec_zero, Pi.zero_apply]
      exact zero_le_one' w
    · exact zero_le_one' w
  · rintro a ⟨h_step_22780, hao⟩
    refine ⟨fun w hw l => ?_, fun w hw k => ?_⟩
    · rw [mulVec_neg, Pi.neg_apply]
      exact le_of_place_lem_104 (h_step_22780 w hw l)
    · rw [Pi.neg_apply]
      exact le_of_place_lem_104 (hao w hw k)

end aux_sym_5167.AuxNs1036
