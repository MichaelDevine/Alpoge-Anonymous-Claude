import Proofs.WittSubspace.WittSubspaceNs696FiltrationMvpolyPoly1098
import Proofs.WittSubspace.WittSubspaceNs696UniversalWittMvpolyPoly
import Proofs.CombinatoricsGraph.WittSubspaceNs696WeightSumProdMem
import Proofs.WittSubspace.WittSubspaceNs696TaylorWittSubspaceEq
import Proofs.PolynomialRings.WittSubspaceNs696SplitPolynomialRings1210
import Proofs.CoreArithmetic.RothTheoremCoreArithmeticExists

namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
theorem polynomialRingsDef_1092 : IsMvpolyPolyPrimeExistsPred64 := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : ExplicitBounds.RothTheorem.coreArithmeticDef_2692 (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    ExplicitBounds.RothTheorem.core_arithmetic_exists_lem_1086 (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem core_arithmetic_eq_lem_3414 : IsPrimeInjNeZeroPred := witt_subspace_prop_lem_868 polynomialRingsDef_1092 mvpoly_poly_eq_lem_2092
    combinatorics_graph_eq_lem_5868 witt_eq_lem_64 polynomial_rings_eq_lem_6570

end ExplicitBounds.WittSubspaceNs696

