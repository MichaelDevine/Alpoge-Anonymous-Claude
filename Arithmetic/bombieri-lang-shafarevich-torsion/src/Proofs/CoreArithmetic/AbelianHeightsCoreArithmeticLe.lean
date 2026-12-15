module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_le_lem_4582 : IsPolynomialRingsMemPred38 := by
  intro M L _ i ζ hζ x hx
  have hle : mvpolyPolyDef_190 M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end Arithmetic2.AbelianHeights
