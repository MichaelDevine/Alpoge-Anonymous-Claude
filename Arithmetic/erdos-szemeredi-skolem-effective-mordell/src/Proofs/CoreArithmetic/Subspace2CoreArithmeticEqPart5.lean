import Proofs.CoreArithmetic.Subspace2SkolemExplicit

namespace Arithmetic2.Roth.Subspace2

theorem core_arithmetic_eq_lem_18196 : SkolemZerosPeriodic skolemPeriod skolemExplicit := fun N M c u0 hc hu => by
  obtain ⟨h0, h⟩ := core_arithmetic_eq_lem_5424 IsCombinatoricsGraphLePred26 abelianHeightsDef_574 combinatorics_graph_eq_lem_2946 core_arithmetic_eq_lem_14702
    N M c u0 hc hu
  have h1 := ExplicitConstantsForm.core_arithmetic_le_lem_3030 N M
  unfold coreArithmeticDef_2100 at h1
  have hB : sumDef_236 IsCombinatoricsGraphLePred26 abelianHeightsDef_574 N M ≤ skolemExplicit N M :=
    (Nat.le_add_right _ _).trans h1
  exact ⟨h0, fun k k' hk hk' => h k k' (hB.trans_lt hk) (hB.trans_lt hk')⟩

end Arithmetic2.Roth.Subspace2
