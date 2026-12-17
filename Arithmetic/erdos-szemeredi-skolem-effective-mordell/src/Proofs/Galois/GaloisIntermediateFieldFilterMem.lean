import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs1944.AuxNs5389

open Filter Height

theorem aux_mem_lem_2754 (k : AuxStruct297) {z : aux_sym_4014} (h : ∀ g : AuxNs181 k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end AuxNs1944.AuxNs5389
