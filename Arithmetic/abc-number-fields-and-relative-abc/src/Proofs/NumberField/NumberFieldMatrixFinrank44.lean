import Proofs.NumberField.NumberFieldPlaceMvpoly135

section

noncomputable section
namespace aux_sym_5167.AuxNs3002
open Module Real NumberField Matrix aux_sym_4157
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

namespace AuxStruct2
variable (g : AuxStruct2 K n)
def aux_decl_136 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end AuxStruct2

end aux_sym_5167.AuxNs3002
