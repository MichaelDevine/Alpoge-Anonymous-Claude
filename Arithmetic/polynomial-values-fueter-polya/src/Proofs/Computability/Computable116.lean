module
public import Proofs.NumberField.NumberFieldPlacePoly27
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly100
public import Proofs.Computability.ComputableDefs2
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace AuxNs3019.AuxNs4497
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs3019.aux_sym_2892

def auxDef_1083 : ℕ → ℕ := aux_sym_1727^[6] auxDef_13708

def auxDef_10083 : ℕ → ℕ := aux_sym_1727^[7] auxDef_12757

def auxDef_13121 : Prop := ∀ G G' : ℕ → ℕ, AuxNs156 1 G G' →
  ((numberFieldSumDef_15 G fun g d => G (g + d)) → auxDef_1089 G') ∧ (numberFieldPlaceMvpolyDef_14 G G → auxDef_8823 G')

theorem aux_lem_13420 {G : ℕ → ℕ} (h : aux_sym_8606 G) : ∀ i, aux_sym_8606 (aux_sym_1727^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (aux_lem_6251 _ (aux_lem_13420 h i)).2.2.1

theorem aux_lem_8996 {G : ℕ → ℕ} (h : aux_sym_8606 G) (i k j : ℕ) : AuxNs156 k (aux_sym_1727^[i] G) (aux_sym_1727^[k + j + i] G) := by
  rw [Function.iterate_add_apply]
  exact (aux_lem_6251 _ (aux_lem_13420 h i)).2.2.2.2.2.2.2.2.2.1 k j

theorem computable_lem_639 (c : computableDef_3) {G : ℕ → ℕ} (h : Computable G) : ∀ i, Computable (aux_sym_1727^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact c _ (computable_lem_639 c h i)

theorem aux_lem_8686 (c : computableDef_3) (e : computableDef_40) (fibre : auxDef_13121) (aux_sym_3265 : AuxNs6255.auxDef_8742)
    (integral : Integral.auxDef_8742) : Computable auxDef_1083 ∧ AuxNs6255.numberFieldPolyFinrankDef_41 auxDef_1083 ∧
      Integral.primeDef_36 (auxDef_1083 0) ∧ Integral.numberFieldFinrankLogDef_32 auxDef_1083 ∧ Integral.auxDef_10317 auxDef_1083 := by
  have f : auxDef_1089 (aux_sym_1727^[1] auxDef_13708) :=
    (fibre _ _ (aux_lem_8996 e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_lem_639 c e.2.1 6, (aux_sym_3265 _ _ (aux_lem_8996 e.1 1 5 0)).1 f,
    (integral _ _ (aux_lem_8996 e.1 1 1 4)).1 f⟩

theorem aux_lem_11154 {G : ℕ → ℕ} (h : aux_sym_8606 G) (frames : numberFieldPlaceMvpolyDef_14 G G) (fibre : auxDef_13121)
    (aux_sym_3265 : AuxNs6255.auxDef_8742) (integral : Integral.auxDef_8742) (aux_sym_10507 : AuxNs2440.auxDef_8742) :
    AuxNs6255.numberFieldFinrankDef_15 (aux_sym_1727^[7] G) ∧ AuxNs6255.numberFieldPolyFinrankDef_11 (aux_sym_1727^[7] G) ∧
      Integral.numberFieldFinrankDef_12 (aux_sym_1727^[7] G) ∧ Integral.numberFieldPolyFinrankDef_9 (aux_sym_1727^[7] G) ∧
      AuxNs2440.AuxNs6350 (aux_sym_1727^[7] G 0) ∧ AuxNs2440.AuxNs3486 (aux_sym_1727^[7] G 0) := by
  have j₁ : AuxNs156 1 G (aux_sym_1727^[1] G) := aux_lem_8996 h 0 1 0
  have h_step_5483 : AuxNs156 1 G (aux_sym_1727^[6] G) := aux_lem_8996 h 0 1 5
  have h_step_1136 : AuxNs156 5 (aux_sym_1727^[1] G) (aux_sym_1727^[6] G) := aux_lem_8996 h 1 5 0
  have h_step_26263 : AuxNs156 5 (aux_sym_1727^[1] G) (aux_sym_1727^[7] G) := aux_lem_8996 h 1 5 1
  have h_step_26763 : AuxNs156 1 (aux_sym_1727^[6] G) (aux_sym_1727^[7] G) := aux_lem_8996 h 6 1 0
  have f₁ := (fibre _ _ j₁).2 frames
  have f₆ := (fibre _ _ h_step_5483).2 frames
  have c₆ := (aux_sym_3265 _ _ h_step_1136).2 f₁
  have h_step_6337 := (aux_sym_3265 _ _ h_step_26263).2 f₁
  have i₇ := integral _ _ h_step_26763
  exact ⟨h_step_6337.1, h_step_6337.2, i₇.2.1 f₆, i₇.2.2 c₆.2, aux_sym_10507 _ _ h_step_26763 f₆ c₆.1 c₆.2⟩

theorem aux_lem_13400 (c : computableDef_3) (e : computableDef_67) (fibre : auxDef_13121) (aux_sym_3265 : AuxNs6255.auxDef_8742)
    (integral : Integral.auxDef_8742) (aux_sym_10507 : AuxNs2440.auxDef_8742) : Computable auxDef_10083 ∧
      AuxNs6255.numberFieldFinrankDef_15 auxDef_10083 ∧ AuxNs6255.numberFieldPolyFinrankDef_11 auxDef_10083 ∧
      Integral.numberFieldFinrankDef_12 auxDef_10083 ∧ Integral.numberFieldPolyFinrankDef_9 auxDef_10083 ∧
      AuxNs2440.AuxNs6350 (auxDef_10083 0) ∧ AuxNs2440.AuxNs3486 (auxDef_10083 0) := by
  unfold auxDef_10083
  exact ⟨computable_lem_639 c e.2.1 7, aux_lem_11154 e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre aux_sym_3265 integral aux_sym_10507⟩

end AuxNs3019.AuxNs4497
