import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe8

namespace aux_sym_5167.AuxNs99
open AuxNs2047

theorem aux_lem_17826 (h : AuxStruct261) : AuxNs1909 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν b hb hr hN
  have := aux_decl_285 L h hW
  obtain ⟨z, a, G, p, c⟩ := exists_of_alg_hom_lem_8 ν hb hr hN
  exact ⟨⟨f, z, G, p, none⟩, rfl, ⟨c.mem, c.aux_le_lem_2592, fun _ e => aux_lem_1651 ν.tr (aux_lem_11360 b) (c.aux_lem_21301 ν.tr e)⟩,
    c.eqn.monic, c.eqn.degree, (c.eqn.ker G).2 dvd_rfl, c.eqn.top,
    fun i j => ⟨coeff_iff_lem_5.1 c.eqn.mem i j, coeff_iff_lem_5.1 c.hmem i j⟩, c.aux_sym_82⟩

end aux_sym_5167.AuxNs99
