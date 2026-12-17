module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehlerLinearMapDef_2 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def linearMapDef_54 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerLinearMapDef_2 L K L' K')

private lemma kaehler_lem_6 (v : Fin g → Ω[K⁄L]) :
    linearMapDef_54 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [linearMapDef_54, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma alg_hom_eq_lem_198 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    linearMapDef_54 L K L' K' (k • x) = algebraMap K K' k • linearMapDef_54 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

theorem aux_lem_14988 : numberFieldDef_234 (g := g) := by
  intro L K _ _ _ _ m hm
  obtain ⟨c, n, S, hc, hcover, h_step_26873⟩ := hm
  refine ⟨c, hc, ?_⟩
  intro L' _ _ _ K' _ _ _ _ _ _ w' O hO
  obtain ⟨k, hk⟩ := hcover (O.comap (algebraMap K K')) fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply L K K',
      IsScalarTower.algebraMap_apply L L' K']
    apply hO
    rw [← RingOfIntegers.mapRingHom_apply]
    exact w'.valuation_le_one _
  obtain ⟨N, a, u, ha, hω⟩ := h_step_26873 k
  refine ⟨N, fun j => algebraMap K K' (a j),
    fun j i => Units.map (algebraMap K K' : K →* K') (u j i), fun j => ?_, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (ha j))
  · have h1 : linearMapDef_54 L K L' K' (m.kaehlerAlgHomCoeffDef L K) = m.kaehlerAlgHomCoeffDef L' K' := by
      rw [AuxNs1953.kaehlerAlgHomCoeffDef, AuxNs1953.kaehlerAlgHomCoeffDef, alg_hom_eq_lem_198, kaehler_lem_6]
      simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← h1, hω, alg_hom_eq_lem_198, map_sum, ← IsScalarTower.algebraMap_apply L K K']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [alg_hom_eq_lem_198, kaehler_lem_6]
    congr 2
    funext i
    simp only [map_smul, KaehlerDifferential.map_D, Units.coe_map, MonoidHom.coe_coe]
    rw [← map_inv₀, algebraMap_smul]

end aux_sym_5167.aux_sym_6953
