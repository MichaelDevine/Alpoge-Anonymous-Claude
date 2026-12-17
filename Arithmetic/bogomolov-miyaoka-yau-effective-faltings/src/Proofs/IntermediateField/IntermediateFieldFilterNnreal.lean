import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_29588 : auxDef_896 := by
  intro aux_sym_4070 sp aux_sym_1771 ta aux_sym_3431 aux_sym_6762 I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D n' p A hD hn htan hmem
  refine aux_sym_4070.transfer I U K φ κ a hφ halg A _ ((aux_sym_1771 K A).2 S D.aux_sym_373 hmem).2 fun L Ω _ _ _ t hB i => ?_
  have := hB.closed
  obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
  obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
  obtain ⟨σ, hσ⟩ := sp.aux_sym_7738 _ _ K F Ω _ _ _ hl
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((aux_sym_6762 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
    ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
  have h4 := aux_sym_3431 S Ω F' _ h1 L t n' p hB hn (h3.mpr htan)
  rw [h2] at h4
  exact h4 ((aux_sym_4070.aux_sym_5298 K L Ω t hB i).1 A _ ((aux_sym_1771 K A).2 S D.aux_sym_373 hmem).1)

end aux_sym_5167.AuxNs6225.AuxStruct29
