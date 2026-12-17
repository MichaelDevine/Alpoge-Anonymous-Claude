module

public import Proofs.Finset.NnrealFinsetDefs3
import Proofs.FourPlaquetteInapproximability
import Proofs.General.AuxModule26
import Proofs.Measure.MeasureFilterContinuousExists2
import Proofs.General.ComapProdEq
import Proofs.General.AuxLemmas1435
import Proofs.Measure.MeasureFilterEnnrealNonempty12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249

theorem aux_lem_19472 : aux_sym_4249.auxDef_520 :=
  let ⟨c⟩ := aux_sym_4249.AuxNs385.four_plaquette_inapproximable.aux_nonempty_lem_60
  aux_sym_4249.AuxNs65.aux_decl_200 c

theorem aux_lem_7493 : ∃ A : aux_sym_279, auxDef_3585 A := by
  obtain ⟨m⟩ := aux_lem_19472
  obtain ⟨m'⟩ := m.prodDef_67.aux_lem_12075
  obtain ⟨P⟩ := m'.aux_nonempty_lem_51
  obtain ⟨Z⟩ := P.aux_nonempty_lem_100
  exact Z.aux_eq_lem_13336

theorem aux_lem_22428 : auxDef_5356 :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun h => ⟨h.aux_sym_9678, h.aux_sym_5940, h.aux_sym_2271, h.aux_sym_1758, h.hip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩⟩

theorem aux_lem_16108 (aux_sym_8186 : ∀ (A : aux_sym_279) (d : AuxNs273 A), d.aux_decl_646 2000) : AuxStruct276 :=
  ⟨aux_lem_7493, aux_sym_4249.aux_nonempty_lem_42, aux_sym_8186, aux_lem_22428⟩

theorem aux_sym_5867 : AuxStruct276 := aux_lem_16108 aux_sym_9833.AuxNs263.aux_lem_9024

end aux_sym_9833
