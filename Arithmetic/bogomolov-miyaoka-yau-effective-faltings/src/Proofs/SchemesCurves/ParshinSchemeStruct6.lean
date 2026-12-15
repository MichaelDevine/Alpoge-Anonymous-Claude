import Proofs.SchemesCurves.ParshinAmple

noncomputable section

namespace Arithmetic2.Parshin

open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential SmoothCurve

def SchemeStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (v : AbsoluteValue F ℝ)
  (O : ValuationSubring F) (ν : ℕ) (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ →
  (∀ a, a ∈ O ↔ v a ≤ 1) → IsSchemePropPred10 C O ν t i → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_2 t a) = algebraMap F C.field a) ∧ ∀ (U : 𝒳 → 𝒳.Opens) (θ : 𝒳 → Ω[𝒳.functionField⁄Base t])
      (x : 𝒳.functionField), (∀ y, y ∈ U y ∧ IsNodalChart t (U y) (θ y)) → Transcendental F (e x) →
        ∃ u : 𝒳 → 𝒳.functionField, (∀ y, θ y ≠ 0 ∧ D (Base t) _ x = u y • θ y) ∧ ∀ (m : ℕ) (s : 𝒳.functionField),
          e s • power_2 F m (D F _ (e x)) ∈ C.pluriforms ∅ m ∧ IsLogarithmic (e s • power_2 F m (D F _ (e x))) v ↔
            ∀ y, s * u y ^ m ∈ submoduleDef_2 (U y)

end Arithmetic2.Parshin
