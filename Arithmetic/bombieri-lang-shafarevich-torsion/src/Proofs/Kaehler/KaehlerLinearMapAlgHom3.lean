module
public import Proofs.Measure.MeasureIntegralIntermediateField

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open KaehlerDifferential

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma aux_lem_33312 : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] aux_lem_33312

variable (g L K L' K') in
private def kaehlerLinearMapDef_4 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j aux_sym_6589 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [aux_sym_6589]) hij }

variable (g L K L' K') in
private def linearMapDef_54 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (kaehlerLinearMapDef_4 g L K L' K')

private lemma alg_hom_lem_115 (c : K) (x : Fin g → K) :
    linearMapDef_54 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, linearMapDef_54, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [kaehlerLinearMapDef_4]

theorem aux_lem_23431 : numberFieldAlgHomDef_9 := by
  intro g L K _ _ _ _ m m₀ a L' K' _ _ _ _ _ _ _ _ h
  have h' := congrArg (linearMapDef_54 g L K L' K') h
  simp only [AuxNs1953.aux_sym_198, ← smul_assoc, smul_eq_mul] at h'
  rw [alg_hom_lem_115, alg_hom_lem_115, map_mul, mul_smul,
    ← IsScalarTower.algebraMap_apply] at h'
  exact h'

end aux_sym_5167.aux_sym_6953
