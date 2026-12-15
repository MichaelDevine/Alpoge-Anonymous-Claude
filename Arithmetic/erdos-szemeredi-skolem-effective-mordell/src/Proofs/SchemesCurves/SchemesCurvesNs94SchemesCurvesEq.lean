module
public import Proofs.SchemesCurves.SchemesCurvesNs94SchemesCurvesEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94

open CategoryTheory AlgebraicGeometry

public theorem schemes_curves_eq_lem_1020 : InjStruct14 := by
  intro L R _ _ _ _ _ A 𝒩 z h
  haveI := schemes_curves_eq_lem_1768 𝒩
  haveI := scheme_prop_lem_22 𝒩 (IsFractionRing.injective R L)
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
  haveI : Nonempty (𝒩.generic ⁻¹ᵁ U) := ⟨⟨_, h.mem_open U.isOpen hz⟩⟩
  rw [schemes_curves_eq_lem_2128] at ht
  have h1 : 𝒩.generic.app U s = 0 := by
    apply A.toOver.left.germToFunctionField_injective (𝒩.generic ⁻¹ᵁ U)
    rw [map_zero]
    exact ht
  rw [Scheme.Hom.app_injective 𝒩.generic U (h1.trans (map_zero _).symm), map_zero]

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94
