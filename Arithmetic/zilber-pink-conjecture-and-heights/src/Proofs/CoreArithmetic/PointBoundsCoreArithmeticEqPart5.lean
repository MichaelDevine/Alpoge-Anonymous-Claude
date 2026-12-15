import Proofs.CoreArithmetic.CoreArithmeticNs844MvpolyPolyLe
import Proofs.CoreArithmetic.CoreArithmeticNs844CoreArithmeticLe
import Proofs.AbelianHeights.CoreArithmeticNs844AbelianHeightsLe

namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 CoreArithmeticNs844

theorem core_arithmetic_eq_lem_2830 : IsWittSubspaceEqPred692 := by
  intro val_fld_5846 prop_fld_480 hsum h_card_hyp_132 h_step_hyp_39962 h_step_hyp_31434 h_step_hyp_12650 h_step_hyp_43964 h_step_hyp_36994 h_step_hyp_23126 h_step_hyp_15364 h_step_hyp_54586 g P T m k N f 𝒞 p s h_sum_hyp_218 h_le_hyp_15198 h𝒞 _ hps
    F _ _ y hy
  obtain ⟨h_le_hyp_5482, -, h_eq_hyp_9320⟩ := prop_fld_480 (g + 1)
  obtain ⟨-, -, -, core_arithmetic_exists_lem_630⟩ := h_eq_hyp_9320 (coreArithmeticDef_1626 (g + 1)) h_le_hyp_5482
  have hKM := h_step_hyp_31434 (g + 1) _ _ (core_arithmetic_exists_lem_630 0 _ fun _ => le_rfl)
  have h12 := core_arithmetic_exists_lem_630 1 _ fun _ => le_rfl
  have h_step_hyp_33864 := h_step_hyp_39962 (g + 1) _ _ h12
  have h23 := core_arithmetic_exists_lem_630 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨h_le_hyp_13138, h_step_hyp_40434, h_step_hyp_22614, hC⟩ := core_arithmetic_le_lem_1114 prop_fld_480 hm
  exact abelian_heights_prop_of_mvpoly_poly_lem_100 hsum h_card_hyp_132 (h_step_hyp_43964 (g + 1) _ _ h23 h_step_hyp_33864 (h_step_hyp_12650 (g + 1) _ _ h12 hKM))
    (h_step_hyp_36994 (g + 1) _ _ h23 h_step_hyp_33864) (h_step_hyp_23126 _ (g + 1) _ _ h23 h_step_hyp_33864 (h_step_hyp_15364 val_fld_5846 _ h_step_hyp_54586)) h_sum_hyp_218 h_le_hyp_15198 h𝒞 hps F hy
    (by have := h_le_hyp_15198.1; omega) h_le_hyp_13138 h_step_hyp_40434 h_step_hyp_22614 (witt_subspace_le_lem_496 val_fld_5846 F _) fun R hR => core_arithmetic_le_lem_4126 val_fld_5846 F (hC R hR)

end Arithmetic2.PointBounds
