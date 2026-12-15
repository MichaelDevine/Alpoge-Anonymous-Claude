module
public import Proofs.AbelianHeights.CorollariesNumberFieldProd90

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_16646 : IsAbelianHeightsEqPred432 := by
  intro h δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun W hΔ artin_galois_exists_of_submodule_matrix_lem => le_trans ?_ (hC W hΔ artin_galois_exists_of_submodule_matrix_lem)⟩
  have hle : |W.Δ| ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| := le_max_right _ _
  exact_mod_cast hle

end Corollaries
