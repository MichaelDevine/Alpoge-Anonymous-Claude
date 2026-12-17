module
public import Proofs.Measure.MeasureIntermediateFieldNumberField3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def kaehlerLinearMapDef (g : ℕ) :
    Ω[K⁄L] [⋀^Fin g]→ₗ[K] (⋀[K']^g Ω[K'⁄L']) where
  toMultilinearMap :=
    ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      (fun _ => KaehlerDifferential.map L L' K K')
  map_eq_zero_of_eq' v i j aux_sym_6589 hij := by
    exact (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
      (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [aux_sym_6589]) hij

private def linearMapDef_120 (g : ℕ) : (⋀[K]^g Ω[K⁄L]) →ₗ[K] (⋀[K']^g Ω[K'⁄L']) :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerLinearMapDef (L := L) (L' := L') g)

private theorem eq_of_number_field_lem_9 [NumberField L] {g : ℕ} (m : AuxNs1953 L K g) :
    linearMapDef_120 (L := L) (L' := L') (K' := K') g m.aux_sym_198 = m.kaehlerAlgHomCoeffDef L' K' := by
  rw [AuxNs1953.aux_sym_198, AuxNs1953.kaehlerAlgHomCoeffDef, map_smul, linearMapDef_120,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← algebraMap_smul K']
  congr 1
  change (exteriorPower.ιMulti K' g) (fun j => KaehlerDifferential.map L L' K K'
    (KaehlerDifferential.D L K (m.coord j : K))) = _
  simp only [KaehlerDifferential.map_D]

theorem aux_lem_25492 : numberFieldDef_51 := by
  intro g L K _ _ _ _ m m' h L' K' _ _ _ _ _ _ _ _
  rw [← eq_of_number_field_lem_9, ← eq_of_number_field_lem_9, show m.aux_sym_198 = m'.aux_sym_198 from h]

end aux_sym_5167.aux_sym_6953
