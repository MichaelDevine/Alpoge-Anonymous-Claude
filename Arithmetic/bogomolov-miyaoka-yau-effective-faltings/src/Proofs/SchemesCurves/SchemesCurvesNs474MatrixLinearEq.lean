import Proofs.SchemesCurves.SchemesCurvesNs474IdealIffScheme
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs474
open CategoryTheory AlgebraicGeometry SmoothCurve

def IsMatrixLinearEqPred784 : Prop := IsSchemePropPred8 fun {E A} _ _ _ _ C _ {𝒳} f i =>
  ∀ y, (f y).asIdeal = ⊥ → (f.stalkMap y).hom.FormallySmooth

theorem reduce (matrix_linear_eq_lem_7804 : SchemesCurvesStruct166) (hint : Integral) (hgen : IsMatrixLinearEqPred784) : IsIdealIffPred16 := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm U δ hc y hy
  obtain ⟨hI, e, -, he, -, -, -⟩ := hint E A C 𝒳 f i hm
  have key := artin_galois_eq_lem_7100 matrix_linear_eq_lem_7804 C f e he U δ hc y hy
  exact ⟨key, fun h0 => key.mp (hgen E A C 𝒳 f i hm y h0)⟩

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs474
