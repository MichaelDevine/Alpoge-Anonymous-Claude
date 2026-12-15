module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
public import Proofs.WittSubspace.WittSubspaceNs188AbsLe912
public import Proofs.WittSubspace.WittSubspaceNs188MvpolyPolyFin
public import Proofs.WittSubspace.WittSubspaceNs188WittSubspaceNe
public import Proofs.WittSubspace.WittSubspaceNs188WittSubspaceEq

@[expose] public section

namespace Arithmetic2.CompleteVarieties

theorem core_arithmetic_eq_lem_14218 : WittSubspaceNs188 := by
  intro F _ _
  exact ⟨fun w x y => ⟨WittSubspaceNs188.core_arithmetic_le_of_sum_lem_2 w x y, WittSubspaceNs188.abs_le_lem_26 w x, WittSubspaceNs188.abs_iff_lem w x,
      WittSubspaceNs188.inf_place_abs_iff_lem w x, WittSubspaceNs188.abs_le_lem_18 w x y⟩,
    fun w N N' => ⟨WittSubspaceNs188.log_le_lem_1168 w N, WittSubspaceNs188.abs_le_lem_2238 w N N', WittSubspaceNs188.log_ne_zero_lem_22 w,
      WittSubspaceNs188.log_abs_ne_zero_lem_4 w N⟩,
    fun _ hx => ⟨WittSubspaceNs188.inf_place_fin_place_log_ne_zero_lem hx, WittSubspaceNs188.fin_place_log_eq_zero_of_sum_lem hx⟩, WittSubspaceNs188.finrank_log_eq_of_sum_lem,
    fun _ _ _ hx => WittSubspaceNs188.log_prop_of_log_height_sum_lem hx⟩

end Arithmetic2.CompleteVarieties
