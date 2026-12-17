module
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe10
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
def intermediateFieldDef_25 (x : F) : aux_sym_328 k k⟮x⟯ k F := aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)

variable {x : F} (hx : auxDef_12956 k x)
include hx

theorem aux_lem_20822 : aux_sym_6047 k k⟮x⟯ := by
  refine aux_sym_6047.aux_sym_60 _ fun e => hx.1 ?_
  have hmem : x ∈ (⊥ : IntermediateField k F) := e ▸ IntermediateField.mem_adjoin_simple_self k x
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem intermediate_field_lem_6 : auxDef_12956 k (IntermediateField.AdjoinSimple.gen k x) := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).1 ?_, ⟨fun y => ?_⟩⟩
  · rw [AdjoinSimple.algebraMap_gen]
    exact hx.1
  · have hy : y ∈ k⟮AdjoinSimple.gen k x⟯ := by
      have aux_sym_5060 : ((k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯)) = k⟮x⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.coe_val,
          AdjoinSimple.coe_gen]
      have : (y : F) ∈ (k⟮AdjoinSimple.gen k x⟯).map (IntermediateField.val k⟮x⟯) := by
        rw [aux_sym_5060]
        exact y.2
      obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 this
      exact (Subtype.ext hzy : z = y) ▸ hz
    exact isSeparable_algebraMap (F := k⟮AdjoinSimple.gen k x⟯) ⟨y, hy⟩

end AuxNs4718
