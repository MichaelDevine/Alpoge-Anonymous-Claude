module
public import Proofs.AbelianHeights.MvpolyPoly1234

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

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

end Transport

theorem schemes_curves_eq_lem_1832 : AbelianHeightsStruct234 (g := g) := by
  intro L K _ _ _ _ m hm
  obtain ⟨c, n, S, hc, hcover, h_mem_hyp_2074⟩ := hm
  refine ⟨c, hc, ?_⟩
  intro L' _ _ _ K' _ _ _ _ _ _ w' O hO
  obtain ⟨k, hk⟩ := hcover (O.comap (algebraMap K K')) fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply L K K',
      IsScalarTower.algebraMap_apply L L' K']
    apply hO
    rw [← RingOfIntegers.mapRingHom_apply]
    exact w'.valuation_le_one _
  obtain ⟨N, a, u, ha, hω⟩ := h_mem_hyp_2074 k
  refine ⟨N, fun j => algebraMap K K' (a j),
    fun j i => Units.map (algebraMap K K' : K →* K') (u j i), fun j => ?_, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (ha j))
  · have h1 : schemesCurvesDef_382 L K L' K' (m.primeSpectrumCoeffDef L K) = m.primeSpectrumCoeffDef L' K' := by
      rw [AbelianHeightsNs168.primeSpectrumCoeffDef, AbelianHeightsNs168.primeSpectrumCoeffDef, schemes_curves_eq_lem_2004, schemes_curves_eq_lem_1350]
      simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← h1, hω, schemes_curves_eq_lem_2004, map_sum, ← IsScalarTower.algebraMap_apply L K K']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [schemes_curves_eq_lem_2004, schemes_curves_eq_lem_1350]
    congr 2
    funext i
    simp only [map_smul, KaehlerDifferential.map_D, Units.coe_map, MonoidHom.coe_coe]
    rw [← map_inv₀, algebraMap_smul]

end Arithmetic2.AbelianHeights
