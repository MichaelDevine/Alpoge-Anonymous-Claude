import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790.CoreArithmeticNs3146

open Filter Height

theorem artin_galois_mem_lem_1382 (k : AlgClosureLoc10) {z : AlgebraicNumbers} (h : ∀ g : CoreArithmeticNs92 k, g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end ArtinGaloisNs790.CoreArithmeticNs3146
