import Proofs.General.AuxModule64
import Proofs.General.AuxModule80
import Proofs.General.AuxModule74
import Proofs.Valuation.ValuationSubmoduleLinearMapDefs

namespace aux_sym_5167.AuxNs6225.Loc

open AuxNs6291

theorem aux_sym_6476 (k : AuxStruct41) (l : AuxStruct222) (v : Val.AuxNs263) : AuxNs210 :=
  have G : aux_decl_563 := ⟨k.aux_sym_5632, k.fld_761, k.aux_sym_3533⟩
  have K := k.loc
  have W := k.form
  have aux_sym_3 := AuxNs2339.aux_lem_5525 G K (AuxNs2339.aux_lem_24244 G K W)
  have st := AuxNs2339.aux_lem_30537 G K
  have ta := AuxNs2339.aux_lem_24555 G K W
  ⟨k, K, aux_sym_141.aux_lem_3929 G K.gaussSum K.fld_2024 K.coord K.factor, AuxNs6143.AuxNs1680, aux_sym_3,
    AuxNs2339.aux_lem_25343 G K (AuxNs2339.aux_sym_5978 k.aux_sym_5632) aux_sym_3, AuxNs2339.aux_lem_25758, AuxNs2339.aux_lem_23818,
    AuxNs2339.aux_lem_21970 G K aux_sym_3 (AuxNs2339.aux_lem_29587 G K (AuxNs2339.aux_lem_7728 G K)),
    AuxNs2339.aux_lem_842 G K (AuxNs2339.aux_lem_11744 G K aux_sym_3), AuxNs2339.aux_lem_26920 G K,
    AuxNs2339.aux_lem_1929 G K (AuxNs2339.aux_lem_32777 G K ta (AuxNs2339.aux_lem_20475 G K W st (AuxNs2339.aux_lem_25003 G K ta)))
      (AuxNs2339.aux_lem_8242 K.skel) (AuxNs2339.aux_lem_10699 G K st (AuxNs2339.aux_lem_5986 G K)),
    l.rings, l.one, l.deg, l.mul, l.aux_sym_10060, l.aux_sym_2895, v⟩

end aux_sym_5167.AuxNs6225.Loc
