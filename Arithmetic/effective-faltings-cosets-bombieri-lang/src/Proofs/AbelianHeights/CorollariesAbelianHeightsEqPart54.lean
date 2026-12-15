module
public import Proofs.AbelianHeights.CorollariesAbelianHeights592

@[expose] public section

namespace Corollaries

open CombinatoricsGraphPointsNs

theorem abelian_heights_eq_lem_1474 : AbelianHeightsStruct192 := by
  intro F _ _ x _
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [AbcStatement.ht, primeSpectrumLogHeightFinrankDef, mvpoly_poly_finrank_eq_zero_lem, Height.logHeight₁_div_eq_logHeight, hx]

end Corollaries
