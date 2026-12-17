import Proofs.Scheme.SchemeNumberFieldKaehler3

noncomputable section

namespace aux_sym_5167.AuxNs6225

open CategoryTheory AlgebraicGeometry NumberField KaehlerDifferential AuxNs2369

def schemeNumberFieldRingHomDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (v : AbsoluteValue F ℝ)
  (O : ValuationSubring F) (ν : ℕ) (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ →
  (∀ a, a ∈ O ↔ v a ≤ 1) → schemeLocalRingDef C O ν t i → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (aux_sym_391 t a) = algebraMap F C.field a) ∧ ∀ (U : 𝒳 → 𝒳.Opens) (θ : 𝒳 → Ω[𝒳.functionField⁄Base t])
      (x : 𝒳.functionField), (∀ y, y ∈ U y ∧ IsNodalChart2 t (U y) (θ y)) → Transcendental F (e x) →
        ∃ u : 𝒳 → 𝒳.functionField, (∀ y, θ y ≠ 0 ∧ D (Base t) _ x = u y • θ y) ∧ ∀ (m : ℕ) (s : 𝒳.functionField),
          e s • aux_decl_196 F m (D F _ (e x)) ∈ C.submoduleIInfDef_2 ∅ m ∧ IsLogarithmic2 (e s • aux_decl_196 F m (D F _ (e x))) v ↔
            ∀ y, s * u y ^ m ∈ aux_decl_58 (U y)

end aux_sym_5167.AuxNs6225
