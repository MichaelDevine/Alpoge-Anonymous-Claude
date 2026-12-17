module
public import Proofs.Computability.Computable30
public import Proofs.General.AuxLemmas918

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_388.AuxNs3439 AuxNs996

theorem aux_lem_17133 (all : auxDef_9066) (lang : AuxNs2869) : auxDef_4892 := by
  intro A hA G' hG'
  have weak : AuxStruct250 (aux_sym_1727^[8] A) := hA.2.1 _ fun b => by simpa using hA.1.aux_sym_4452 0 8 b
  have sections : AuxNs5666.numberFieldMvpolyFinrankDef_101 (aux_sym_1727^[9] A) :=
    aux_lem_1539 _ _ (aux_lem_20715 hA.1 8 fun _ => le_rfl) weak.aux_sym_5867.1 weak.aux_sym_5867.2.2.2.2.2.2.2.1
      weak.aux_sym_7000
  have aux_sym_4057 : auxDef_9033 (aux_sym_1727^[9] A) (aux_sym_1727^[9] A) := (all A hA _ fun _ => le_rfl).2.2
  exact lang _ _ (aux_lem_20715 hA.1 9 hG') sections aux_sym_4057

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
