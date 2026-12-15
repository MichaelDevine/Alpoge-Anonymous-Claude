module
public import Proofs.WittSubspace.AbelianHeightsWittSubspace512

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def schemesCurvesDef_474 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def schemesCurvesDef_382 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (schemesCurvesDef_474 L K L' K')

private lemma schemes_curves_eq_lem_1350 (v : Fin g → Ω[K⁄L]) :
    schemesCurvesDef_382 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [schemesCurvesDef_382, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma schemes_curves_eq_lem_2004 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    schemesCurvesDef_382 L K L' K' (k • x) = algebraMap K K' k • schemesCurvesDef_382 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

private lemma schemes_curves_eq_lem_624 (f : Fin (g + 1) → K) :
    schemesCurvesDef_382 L K L' K' (wittSubspaceDef_512 L f) =
      wittSubspaceDef_512 L' (fun j => algebraMap K K' (f j)) := by
  simp only [wittSubspaceDef_512, map_sum, schemes_curves_eq_lem_2004, schemes_curves_eq_lem_1350, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma schemes_curves_eq_lem_1012 [NumberField L] (m : AbelianHeightsNs168 L K g) :
    schemesCurvesDef_382 L K L' K' (m.primeSpectrumCoeffDef L K) = m.primeSpectrumCoeffDef L' K' := by
  rw [AbelianHeightsNs168.primeSpectrumCoeffDef, AbelianHeightsNs168.primeSpectrumCoeffDef, schemes_curves_eq_lem_2004, schemes_curves_eq_lem_1350]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem schemes_curves_eq_lem_3516 : IsWittSubspaceEqPred438 := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← schemes_curves_eq_lem_624 L K L' K', h, schemes_curves_eq_lem_2004, schemes_curves_eq_lem_1012]

end Arithmetic2.AbelianHeights
