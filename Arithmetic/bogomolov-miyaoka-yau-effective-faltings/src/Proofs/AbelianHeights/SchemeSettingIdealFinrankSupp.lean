module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module

def IdealFinrankSuppStruct : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : SchemesCurvesNs610 k)
    (D : V.X.IdealSheafData), SchemesCurvesNs636 D →
  ∀ (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.IsMvpolyPolyIdealExistsPred140 D a (ω i)) →
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
  ∀ P : V.CoreArithmeticNs62 F, P.pt ∉ Z → P.pt ∉ D.support →
  ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), SchemesCurvesNs610.IsSchemesCurvesPropPred26 P V.coord y →
    SchemesCurvesNs610.IsSchemesCurvesPropPred26 P ω z →
    Height.logHeight z / finrank k F ≤ V.idealDef_112 D y +
      (Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|) +
      (a + ε) * (Height.logHeight y / finrank k F) + C

def IsAbelianHeightsEqPred292 : Prop := AbcStatement.IsAbelianHeightsExistsPred258 → IdealFinrankSuppStruct

end Arithmetic2.V.SchemeSetting
