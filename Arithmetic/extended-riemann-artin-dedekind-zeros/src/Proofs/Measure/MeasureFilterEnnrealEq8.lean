module

public import Proofs.Measure.MeasureIntegrableIntegralIff5
public import Proofs.Measure.MeasureIntegralEventuallyLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem aux_eq_lem_6961 (T : Icc b a) (U : L) :
    val (T ⊓ auxDef_3954 b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb : b ≤ T.1 := T.2.1
  have hT : (T ⊓ auxDef_3954 b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := AuxStruct315.aux_sym_4634 (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [aux_sym_7861.aux_eq_lem_1032, hT]
  linarith

theorem aux_eq_lem_8863 (T : Icc b a) (x : aux_sym_6440 L) :
    aux_sym_6129 (aux_sym_294 T) (aux_sym_81 b a x) = aux_sym_6129 (aux_sym_294 T.1) x - aux_sym_6129 (aux_sym_294 b) x := by
  rw [integral_le_lem_47, integral_le_lem_47, integral_le_lem_47,
    ← integral_sub (integrable_le_lem_2 _ _) (integrable_le_lem_2 _ _)]
  congr 1
  ext c
  have hs : (aux_sym_81 b a x).step c = auxDef_3954 b a (x.step c) := by
    unfold aux_sym_6440.aux_sym_81
    exact aux_sym_6440.aux_eq_lem_6468 _ _ _ _ _ _ _
  rw [hs, aux_eq_lem_6961, aux_sym_7861.aux_eq_lem_1032]
  split_ifs <;> ring

theorem aux_eq_lem_6573 (x : aux_sym_6440 L) : (aux_sym_81 b a x).aux_sym_181 = aux_sym_6129 (aux_sym_294 a) x - aux_sym_6129 (aux_sym_294 b) x := by
  rw [← aux_eq_lem_4633, aux_eq_lem_8863]
  rfl

variable {x x' : aux_sym_6440 L}

end Icc

end aux_sym_4249.aux_sym_6440.AuxNs820
