import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.Valuation.ValuationPolyFinrank
set_option autoImplicit false

namespace AuxNs2186.AuxNs2350.W

theorem aux_sym_6961 : AuxNs2186.W.finsetDef_203 := by
  intro k F _ _ _ _ d Δ m e
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨f, S, N, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7⟩ := poly_finset_le_lem_7 d Δ m e
  refine ⟨f, S, N, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, fun O o γ l h => ?_⟩
  obtain ⟨b, c⟩ := a7 O (fun n => by simpa only [map_inv₀, map_natCast] using o (n : k)⁻¹) γ l h
  rintro a (s | ⟨i, rfl⟩)
  · exact b a s
  · exact c i
end AuxNs2186.AuxNs2350.W
