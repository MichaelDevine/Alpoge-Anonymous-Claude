import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero
set_option autoImplicit false

namespace AuxNs2186.AuxNs1550
theorem aux_sym_6931 : AuxNs2186.auxDef_8218 := by
  intro k _ _ _ K ι ν _ _ _ _ ξ a y X hy hi x hx
  by_cases h : ∀ i, ∑ j, a i j * x j = 0
  · exact ⟨x, hx, h, .inl rfl⟩
  obtain ⟨i, p0⟩ := not_forall.1 h
  obtain ⟨E, _, _, aux_sym_1945, α, v, w, s, q, aux_sym_6589, hw, hs⟩ := aux_sym_5632 hy hi (fun P z => hx z) p0
  exact ⟨s, fun P z => val hw P (q P z), hs, .inr ⟨E, _, _, aux_sym_1945, α, v, w, aux_sym_6589, hw, fun _ _ u P z => val u P (q P z)⟩⟩
end AuxNs2186.AuxNs1550
