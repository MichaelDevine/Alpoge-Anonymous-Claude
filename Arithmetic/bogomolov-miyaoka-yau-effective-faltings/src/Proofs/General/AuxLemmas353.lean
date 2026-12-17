import Proofs.General.AuxLemmas296

namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs2205
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_lem_20790 : auxDef_6383 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_step_54861, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 g E hE => ?_⟩
  have aux_sym_5944 : auxDef_1178 g⁻¹ (auxDef_1178 g Z) = Z := funext fun α => aux_sym_1256.AuxNs811.aux_eq_lem_7773 g (Z α)
  have h_step_42058 : zmodDef_125 ((P : ℕ) ^ n) Z (fun α => aux_decl_574 g⁻¹ (E α)) p := by
    have := h_step_54861 _ (auxDef_1178 g Z) E p hE (fun α => (hL α).aux_decl_574 g) g⁻¹
    rwa [aux_sym_5944] at this
  have h_step_266 : (fun α => aux_decl_574 g (aux_decl_574 g⁻¹ (E α))) = E := funext fun α => by
    simpa using aux_sym_1256.AuxNs811.aux_eq_lem_7773 g⁻¹ (E α)
  have key := hw P hP (fun α => aux_decl_574 g⁻¹ (E α)) g h_step_42058.1
  rw [h_step_266] at key
  have h_step_23599 : A.auxDef_6224 P (g • y) = g • A.auxDef_6224 P y := aux_sym_279.aux_lem_31005 P g y
  rw [← key, h_step_23599, dist_smul]
  exact hT P hP h_step_55255 _ h_step_42058

theorem aux_lem_19888 : auxDef_383 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP h_step_55255 E hE => h' P hP h_step_55255 g E hE⟩

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs2205
