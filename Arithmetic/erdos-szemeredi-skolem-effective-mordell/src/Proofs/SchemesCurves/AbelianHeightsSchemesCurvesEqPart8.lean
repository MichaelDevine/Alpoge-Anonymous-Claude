module
public import Proofs.AbelianHeights.MatrixAbsMatrix

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open KaehlerDifferential

variable {g : ℕ} {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private lemma schemes_curves_eq_lem_4090 : SMulCommClass L' K K' :=
  ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩

attribute [local instance] schemes_curves_eq_lem_4090

variable (g L K L' K') in
private def schemesCurvesDef_870 : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  { ((exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K).compLinearMap
      fun _ => (KaehlerDifferential.map L L' K K').restrictScalars K with
    map_eq_zero_of_eq' := fun v i j core_arithmetic_eq_lem_15176 hij =>
      (exteriorPower.ιMulti K' g).map_eq_zero_of_eq
        (fun k => KaehlerDifferential.map L L' K K' (v k)) (by simp only [core_arithmetic_eq_lem_15176]) hij }

variable (g L K L' K') in
private def schemesCurvesDef_382 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (schemesCurvesDef_870 g L K L' K')

private lemma schemes_curves_eq_lem_2256 (c : K) (x : Fin g → K) :
    schemesCurvesDef_382 g L K L' K' (c • exteriorPower.ιMulti K g fun j => D L K (x j)) =
      algebraMap K K' c • exteriorPower.ιMulti K' g fun j => D L' K' (algebraMap K K' (x j)) := by
  rw [LinearMap.map_smul, schemesCurvesDef_382, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    algebraMap_smul]
  simp [schemesCurvesDef_870]

theorem schemes_curves_eq_lem_2848 : IsAbelianHeightsEqPred334 := by
  intro g L K _ _ _ _ m m₀ a L' K' _ _ _ _ _ _ _ _ h
  have h' := congrArg (schemesCurvesDef_382 g L K L' K') h
  simp only [AbelianHeightsNs168.sum_eq_lem_32, ← smul_assoc, smul_eq_mul] at h'
  rw [schemes_curves_eq_lem_2256, schemes_curves_eq_lem_2256, map_mul, mul_smul,
    ← IsScalarTower.algebraMap_apply] at h'
  exact h'

end Arithmetic2.AbelianHeights
