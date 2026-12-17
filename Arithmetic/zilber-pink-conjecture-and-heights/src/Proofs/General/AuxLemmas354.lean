import Proofs.NumberField.NumberFieldPlaceMvpoly40

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open aux_sym_5167.aux_sym_10058

theorem aux_lem_24658 (hE : AuxNs2471) (hR : numberFieldMvpolyFinrankDef_117) (hF : numberFieldMvpolyDef_11) : numberFieldMvpolyExpDef := by
  intro F _ _ q r K G H a b hr hG hH hc hb aux_sym_6589 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb aux_sym_6589 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
