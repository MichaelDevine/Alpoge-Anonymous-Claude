module
public import Proofs.IntermediateField.IntermediateFieldFinrankAlgHom3

@[expose] public section

namespace aux_sym_5167.aux_sym_9420

theorem aux_lem_7390 : auxDef_3763 := by
  intro F K _ _ _ _ O O' hO h_step_27837 hle
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨c, hc⟩ := h_step_27837.2 x hx
  have hnon : x - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : x - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

end aux_sym_5167.aux_sym_9420
