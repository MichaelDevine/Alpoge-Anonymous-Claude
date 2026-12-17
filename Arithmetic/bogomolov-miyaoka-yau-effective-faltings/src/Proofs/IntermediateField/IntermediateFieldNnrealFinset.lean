import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal Classical

theorem aux_lem_25230 : auxDef_4391 := by
  intro M _ A B
  refine ⟨A ∪ B ∪ Finset.image₂ (· * ·) A B, by intro a; simp +contextual, by intro a; simp +contextual,
    funext fun v => ?_⟩
  rw [Pi.add_apply, aux_decl_224, aux_decl_224, aux_decl_224, ← Real.log_mul (aux_lt_lem_477 _ _).ne' (aux_lt_lem_477 _ _).ne', ← NNReal.coe_mul]
  congr 2
  simp only [size, id, Finset.sup_union, Finset.sup_image₂_left, map_mul, NNReal.mul_sup, NNReal.sup_mul, mul_one,
    one_mul, ← NNReal.mul_finset_sup, ← NNReal.finset_sup_mul, sup_assoc]

end aux_sym_5167.AuxNs727.AuxNs266
