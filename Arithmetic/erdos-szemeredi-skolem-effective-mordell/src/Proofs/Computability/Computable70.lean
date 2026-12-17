import Proofs.Computability.ExpComputable
import Proofs.General.AuxLemmas998

namespace aux_sym_5167.AuxNs191.AuxNs380

noncomputable def auxDef_14012 (N M : ℕ) : ℕ :=
  auxDef_10030 (auxDef_10265 (aux_decl_815 auxDef_6059) auxDef_4992) auxDef_9329 N M

private theorem computable_lem_195 :
    Computable fun q : ℕ × ℕ × ℕ => auxDef_10265 (aux_decl_815 auxDef_6059) auxDef_4992 q.1 q.2.1 q.2.2 :=
  (aux_lem_2698 _ auxDef_4992 (aux_lem_18893 _ computable_lem_697)
    computable_lem_352).of_eq fun _ => rfl

private theorem computable_lem_77 : Computable fun q : ℕ × ℕ => auxDef_9329 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [auxDef_9329]; ring

theorem aux_lem_29329 :
    SkolemZerosPeriodicInternal skolemPeriod_2
      (finsetSumDef_49 (auxDef_10265 (aux_decl_815 auxDef_6059) auxDef_4992) auxDef_9329) :=
  aux_lem_7030 _ _ aux_lem_31332 aux_lem_19024

theorem aux_lem_18935 : SkolemBoundInternal auxDef_14012 :=
  aux_lem_4832 _ _ aux_lem_31332 aux_lem_19024

theorem computable_lem_659 : Computable₂ auxDef_14012 :=
  (aux_lem_32490 _ _ computable_lem_195 computable_lem_77).2.2

theorem aux_lem_3780 : computableDef_4 :=
  ⟨auxDef_14012, computable_lem_659, aux_lem_18935⟩

theorem skolemDecidable : SkolemDecidableInternal :=
  aux_lem_19469 aux_lem_21258 _ computable_lem_659 aux_lem_18935

theorem skolemZeroSet : SkolemZeroSetInternal := by
  have hc := aux_lem_32490 _ _ computable_lem_195 computable_lem_77
  exact aux_lem_31336 aux_lem_21258 _ _ hc.1 hc.2.1 aux_lem_29329

end aux_sym_5167.AuxNs191.AuxNs380
