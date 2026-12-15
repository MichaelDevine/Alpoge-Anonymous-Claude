module
public import Proofs.SchemesCurves.SchemeSettingBombieriLang

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

theorem polynomial_rings_eq_lem_482 : SchemesCurvesStruct278 := by
  intro k K _ _ _ _ _ n ⟨s, hs⟩
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hs⟩

end Arithmetic2.V.SchemeSetting
