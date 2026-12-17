import Proofs.Computability.Computable25
import Proofs.Computability.Computable13

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167 aux_sym_5167.aux_sym_349

theorem aux_lem_15740 : computableDef_194 := fun _ _ s _ _ hm hk =>
  have cl := computable_lem_517 s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computable_lem_62 s Computable.fst (computable_lem_726 Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)

theorem aux_lem_14380 : computableDef_30 := fun _ _ _ _ _ hc aux_sym_5952 hQ => computable_lem_224 hc Computable.fst Computable.snd aux_sym_5952 hQ

theorem aux_lem_6262 : computableDef_72 := fun _ _ =>
  aux_sym_828 (aux_sym_828 (aux_sym_435 32) (aux_lem_67 (aux_sym_10502 Computable.id (aux_sym_435 1)) (aux_sym_435 2)))
    (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 128) (aux_lem_67 (aux_sym_10502 Computable.id (aux_sym_435 2)) (aux_sym_435 2)))
      (aux_lem_67 (aux_sym_10502 Computable.id (aux_sym_435 2)) (aux_sym_435 5))) (aux_sym_828 (aux_sym_435 16) (aux_lem_67 (aux_sym_10502 Computable.id (aux_sym_435 2)) (aux_sym_435 5))))
      (aux_sym_828 (aux_sym_435 16) (aux_lem_67 (aux_sym_10502 Computable.id (aux_sym_435 1)) (aux_sym_435 3))))

theorem aux_lem_8361 : computableDef_96 := fun _ _ =>
  aux_lem_67 (aux_sym_435 2) (aux_lem_67 (aux_sym_435 2) (aux_lem_67 (aux_sym_435 2) (aux_sym_10502 Computable.id (aux_sym_435 4))))

theorem aux_lem_21739 : computableDef_173 := fun _ _ =>
  aux_sym_828 (aux_sym_435 100) (aux_sym_10502 (aux_sym_828 (aux_sym_435 100) (aux_lem_67 (aux_sym_10502 Computable.fst (aux_sym_435 1)) (aux_sym_435 3)))
    (aux_sym_828 (aux_sym_10502 Computable.fst (aux_sym_435 1)) (aux_lem_67 Computable.snd (aux_sym_435 4))))

end aux_sym_5167.E.AuxNs377
