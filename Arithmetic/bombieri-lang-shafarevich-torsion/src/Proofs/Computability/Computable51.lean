import Proofs.Computability.Computable44
import Proofs.NumberField.NumberFieldMvpolyPoly45
import Proofs.Computability.Computable21
import Proofs.Derivation.DerivationMvpolyPoly25

namespace aux_sym_5167.D

def auxDef_11053 : ℕ → ℕ → ℕ → ℕ := auxDef_10246 auxDef_4872

theorem aux_lem_5653 : aux_sym_2011 auxDef_11053 := aux_lem_31201 aux_lem_11426

theorem aux_sym_3671 : auxDef_3550 := aux_lem_29414 aux_lem_11426

private theorem computable_lem_336 :
    Computable fun q : ℕ × ℕ × ℕ => auxDef_4872 q.1 q.2.1 q.2.2 := by
  unfold auxDef_4872
  exact aux_sym_828 (aux_sym_435 100) (aux_lem_67 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)) (aux_sym_435 2)) (aux_sym_435 3))

theorem aux_lem_8382 : computableDef_102 :=
  of_computable_lem_46 aux_lem_11426 aux_lem_25570 computable_lem_336

theorem aux_lem_9514 : AuxNs3704.auxDef_7997 := aux_lem_22491 aux_lem_11426

theorem aux_lem_26580 : AuxNs3704.computableDef_160 :=
  of_computable_lem_29 aux_lem_11426 aux_lem_25570 computable_lem_336

end aux_sym_5167.D
