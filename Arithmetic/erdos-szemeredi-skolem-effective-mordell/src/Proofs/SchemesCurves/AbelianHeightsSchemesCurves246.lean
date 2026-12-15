module
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def schemesCurvesDef_246 (g : ℕ) :
    Ω[K⁄L] [⋀^Fin g]→ₗ[K] (⋀[K']^g Ω[K'⁄L']) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      (fun _ => KaehlerDifferential.map L L' K K')
  map_eq_zero_of_eq' v i j core_arithmetic_eq_lem_15176 hij := by
    exact (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
      (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [core_arithmetic_eq_lem_15176]) hij

private def schemesCurvesDef_796 (g : ℕ) : (⋀[K]^g Ω[K⁄L]) →ₗ[K] (⋀[K']^g Ω[K'⁄L']) :=
  exteriorPower.alternatingMapLinearEquiv (schemesCurvesDef_246 (L := L) (L' := L') g)

private theorem schemes_curves_prop_lem_282 [NumberField L] {g : ℕ} (m : AbelianHeightsNs168 L K g) :
    schemesCurvesDef_796 (L := L) (L' := L') (K' := K') g m.sum_eq_lem_32 = m.primeSpectrumCoeffDef L' K' := by
  rw [AbelianHeightsNs168.sum_eq_lem_32, AbelianHeightsNs168.primeSpectrumCoeffDef, map_smul, schemesCurvesDef_796,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← algebraMap_smul K']
  congr 1
  change (exteriorPower.ιMulti K' g) (fun j => KaehlerDifferential.map L L' K K'
    (KaehlerDifferential.D L K (m.coord j : K))) = _
  simp only [KaehlerDifferential.map_D]

theorem schemes_curves_eq_lem_3110 : IsPolynomialRingsEqPred276 := by
  intro g L K _ _ _ _ m m' h L' K' _ _ _ _ _ _ _ _
  rw [← schemes_curves_prop_lem_282, ← schemes_curves_prop_lem_282, show m.sum_eq_lem_32 = m'.sum_eq_lem_32 from h]

end Arithmetic2.AbelianHeights
