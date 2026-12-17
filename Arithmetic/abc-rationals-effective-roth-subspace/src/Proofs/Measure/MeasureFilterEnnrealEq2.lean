module

public import Proofs.Measure.MeasureIntegrableIntegralIff2
public import Proofs.Measure.MeasureIntegralFilterLe2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem aux_eq_lem_6961 (T : Icc b a) (U : L) : val (T ⊓ auxDef_3954 b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := AuxStruct315.aux_sym_4634 b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem aux_eq_lem_8863 (T : Icc b a) (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_294 T) (aux_sym_81 b a x) = aux_sym_6129 (aux_sym_294 T.1) x - aux_sym_6129 (aux_sym_294 b) x := by
  simp only [integral_le_lem_47]
  rw [← integral_sub (integrable_le_lem_2 _ x) (integrable_le_lem_2 _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := aux_eq_lem_6961 T (x.step c)
  have h' := aux_sym_7861.aux_eq_lem_1032 T
  dsimp only
  rw [show (aux_sym_81 b a x).step c = auxDef_3954 b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem aux_eq_lem_6573 (x : aux_sym_6440 L) : (aux_sym_81 b a x).aux_sym_181 = aux_sym_6129 (aux_sym_294 a) x - aux_sym_6129 (aux_sym_294 b) x := by
  rw [← aux_eq_lem_4633, aux_eq_lem_8863]
  rfl

variable {x x' : aux_sym_6440 L}

end Icc

end aux_sym_4249.aux_sym_6440.AuxNs820
