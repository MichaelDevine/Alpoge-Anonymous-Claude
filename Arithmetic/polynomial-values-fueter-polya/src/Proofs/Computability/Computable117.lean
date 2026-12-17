module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly73
public import Proofs.Computability.Computable116
public import Proofs.NumberField.NumberFieldPolyFinrank27
public import Proofs.NumberField.NumberFieldPolyFinrankLe27

@[expose] public section

namespace AuxNs3019.AuxNs4497
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs3019.aux_sym_2892

theorem aux_lem_20761 : AuxNs6255.auxDef_8742 := AuxNs6255.aux_lem_22870

theorem aux_lem_16794 : AuxNs6255.AuxNs929 := AuxNs6255.aux_lem_24587

theorem computable_lem_36 (c : computableDef_3) (e : computableDef_40) (fibre : auxDef_13121) :
    Computable auxDef_1083 ∧ AuxNs6255.numberFieldPolyFinrankDef_41 auxDef_1083 := by
  have f : auxDef_1089 (aux_sym_1727^[1] auxDef_13708) :=
    (fibre _ _ (aux_lem_8996 e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_lem_639 c e.2.1 6, (AuxNs6255.aux_lem_22870 _ _ (aux_lem_8996 e.1 1 5 0)).1 f⟩

theorem aux_lem_21638 {G : ℕ → ℕ} (h : aux_sym_8606 G) (frames : numberFieldPlaceMvpolyDef_14 G G) (fibre : auxDef_13121) :
    AuxNs6255.numberFieldFinrankDef_15 (aux_sym_1727^[7] G) ∧ AuxNs6255.numberFieldPolyFinrankDef_11 (aux_sym_1727^[7] G) := by
  have j₁ : AuxNs156 1 G (aux_sym_1727^[1] G) := aux_lem_8996 h 0 1 0
  have h_step_26263 : AuxNs156 5 (aux_sym_1727^[1] G) (aux_sym_1727^[7] G) := aux_lem_8996 h 1 5 1
  exact (AuxNs6255.aux_lem_22870 _ _ h_step_26263).2 ((fibre _ _ j₁).2 frames)

theorem computable_lem_258 (c : computableDef_3) (e : computableDef_67) (fibre : auxDef_13121) :
    Computable auxDef_10083 ∧ AuxNs6255.numberFieldFinrankDef_15 auxDef_10083 ∧ AuxNs6255.numberFieldPolyFinrankDef_11 auxDef_10083 := by
  unfold auxDef_10083
  exact ⟨computable_lem_639 c e.2.1 7, aux_lem_21638 e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre⟩

theorem computable_lem_148 (c : computableDef_3) (e : computableDef_40) (fibre : auxDef_13121)
    (integral : Integral.auxDef_8742) : Computable auxDef_1083 ∧ AuxNs6255.numberFieldPolyFinrankDef_41 auxDef_1083 ∧
      Integral.primeDef_36 (auxDef_1083 0) ∧ Integral.numberFieldFinrankLogDef_32 auxDef_1083 ∧
        Integral.auxDef_10317 auxDef_1083 :=
  aux_lem_8686 c e fibre AuxNs6255.aux_lem_22870 integral

theorem computable_lem_13 (c : computableDef_3) (e : computableDef_67) (fibre : auxDef_13121)
    (integral : Integral.auxDef_8742) (aux_sym_10507 : AuxNs2440.auxDef_8742) : Computable auxDef_10083 ∧
      AuxNs6255.numberFieldFinrankDef_15 auxDef_10083 ∧ AuxNs6255.numberFieldPolyFinrankDef_11 auxDef_10083 ∧
      Integral.numberFieldFinrankDef_12 auxDef_10083 ∧ Integral.numberFieldPolyFinrankDef_9 auxDef_10083 ∧
      AuxNs2440.AuxNs6350 (auxDef_10083 0) ∧ AuxNs2440.AuxNs3486 (auxDef_10083 0) :=
  aux_lem_13400 c e fibre AuxNs6255.aux_lem_22870 integral aux_sym_10507

end AuxNs3019.AuxNs4497
