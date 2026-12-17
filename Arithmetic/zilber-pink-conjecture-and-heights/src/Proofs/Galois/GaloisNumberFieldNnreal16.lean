module
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDist24

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.AuxNs1526.aux_sym_6757 {y : h.W.M.F} (hy : h.AuxNs1526 y) : auxDef_10762 y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset aux_sym_247, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact aux_exists_lem_524 (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, of_finset_lem_191 fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact aux_sym_3844.aux_lem_29683 (subset_of_finset_lem_5 (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (aux_sym_3844.aux_mem_lem_2453 (hf _ hm))

end aux_sym_9833.Field
