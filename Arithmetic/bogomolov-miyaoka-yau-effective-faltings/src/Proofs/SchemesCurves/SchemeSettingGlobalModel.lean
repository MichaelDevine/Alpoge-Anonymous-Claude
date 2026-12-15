import Proofs.SchemesCurves.SchemeSettingChart

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open AlgebraicGeometry NumberField

def GlobalModel : Prop := ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus ∧ IsStable C f i

end Arithmetic2.Parshin.SchemeSetting
