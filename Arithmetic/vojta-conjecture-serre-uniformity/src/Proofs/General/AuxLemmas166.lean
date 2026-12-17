import Proofs.Topology.ZmodPrimeFilter9

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (zmodPrimeDef_17)

theorem aux_lem_3560 : primeDef_173 := by
  intro p _ _ W h
  refine ⟨fun x y => AuxStruct53.aux_eq_lem_10995 _ h x y, fun n x hu hd hx => ?_⟩
  have aux_sym_4773 := aux_sym_3844.aux_lem_13510 _ (W.fld_1840 h Unit) n.aux_sym_2786 hx
  change aux_sym_6440.AuxNs5301 (h • n.up) (h • n.aux_sym_9054) (h • x) at aux_sym_4773
  rwa [hu, hd] at aux_sym_4773

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs36
