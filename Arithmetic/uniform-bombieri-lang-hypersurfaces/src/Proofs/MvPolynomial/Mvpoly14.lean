import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero17
set_option autoImplicit false

namespace AuxNs2186.AuxNs4030
theorem sym : AuxNs2186.auxDef_3028 := by
  intro k E _ _ _ _ _ _ ψ hψ ν _ α α0
  obtain ⟨P, h⟩ := aux_decl_21 hψ α0
  refine ⟨(MvPolynomial.optionEquivLeft k ν).symm P, fun c => ?_⟩
  obtain ⟨v, t, a, b⟩ := h c
  exact ⟨v, t, (opt c P).trans a, b⟩
end AuxNs2186.AuxNs4030
