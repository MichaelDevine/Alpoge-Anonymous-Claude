module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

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

private lemma alg_hom_lem_41 (f : Fin (g + 1) → K) :
    linearMapDef_54 L K L' K' (kaehlerSumDef L f) =
      kaehlerSumDef L' (fun j => algebraMap K K' (f j)) := by
  simp only [kaehlerSumDef, map_sum, alg_hom_eq_lem_198, kaehler_lem_6, KaehlerDifferential.map_D,
    map_mul, map_pow, map_neg, map_one]

private lemma eq_of_number_field_lem_20 [NumberField L] (m : AuxNs1953 L K g) :
    linearMapDef_54 L K L' K' (m.kaehlerAlgHomCoeffDef L K) = m.kaehlerAlgHomCoeffDef L' K' := by
  rw [AuxNs1953.kaehlerAlgHomCoeffDef, AuxNs1953.kaehlerAlgHomCoeffDef, alg_hom_eq_lem_198, kaehler_lem_6]
  simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]

end Transport

theorem aux_lem_28845 : numberFieldAlgHomDef_7 := by
  intro g L K _ _ _ _ m L' _ _ _ K' _ _ _ _ _ _ f e h
  rw [← alg_hom_lem_41 L K L' K', h, alg_hom_eq_lem_198, eq_of_number_field_lem_20]

end aux_sym_5167.aux_sym_6953
