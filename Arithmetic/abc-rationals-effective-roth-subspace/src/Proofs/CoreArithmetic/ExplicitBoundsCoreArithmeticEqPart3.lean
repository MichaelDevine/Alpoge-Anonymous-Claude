import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart2
import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbsPart2

namespace ExplicitBounds

open AbcStatement

theorem core_arithmetic_eq_lem_14682 (h : IsAbelianHeightsExistsPred188) : IsAbelianHeightsExistsPred142 :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end ExplicitBounds
