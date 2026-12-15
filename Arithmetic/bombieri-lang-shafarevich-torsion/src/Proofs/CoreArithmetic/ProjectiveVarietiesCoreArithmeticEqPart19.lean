import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmetic590
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmetic2068

namespace ProjectiveVarieties

theorem core_arithmetic_eq_lem_118 : Torsion2 := fun a ha => (core_arithmetic_eq_lem_136 ha (core_arithmetic_eq_lem_9254 a ha)).1

theorem core_arithmetic_lt_lem_56 : IsAbelianHeightsEqPred2 := core_arithmetic_eq_lem_118 1 one_pos

theorem core_arithmetic_eq_lem_23402 (a : ℕ) (ha : 0 < a) : IsMvpolyPolyIdealExistsPred154 a 0 := (core_arithmetic_eq_lem_136 ha (core_arithmetic_eq_lem_9254 a ha)).2

end ProjectiveVarieties
