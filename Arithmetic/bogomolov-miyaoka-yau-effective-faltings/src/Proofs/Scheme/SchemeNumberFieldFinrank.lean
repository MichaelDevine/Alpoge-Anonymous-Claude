import Proofs.Scheme.MeasureIntegralScheme

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain AuxNs2369 IsLocalRing

def auxDef_12975 (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : AuxNs2369 F)
    (C' : AuxNs2369 E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : AuxNs2369 F)
    (C' : AuxNs2369 E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    schemeAlgHomDef p → P C C' f i

def finrankDef_70 : Prop := auxDef_12975 fun {_ E} _ _ _ _ _ C C' _ f i => AuxNs6188 C' f i → 2 ≤ C.aux_sym_2928 →
  finrank (𝓞 E) (auxDef_6 C' f i 1) = C.aux_sym_2928 ∧ ∀ m ≥ 2, finrank (𝓞 E) (auxDef_6 C' f i m) = (2 * m - 1) * (C.aux_sym_2928 - 1)

def schemeNumberFieldAlgHomDef : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : AuxNs2369 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), AuxNs6188 C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ schemeMvpolyIdealDef (Limits.pullback.snd f o) y 0

def finrankIdealLogDef_2 (g d : ℕ) (ε A : ℝ) : Prop := auxDef_12975 fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.aux_sym_2928 = g →
  aux_decl_355 C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → auxDef_6 C' f i 1) (ξ₂ : Fin n₂ → auxDef_6 C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), AuxNs564 C' f i 1 ξ₁ s₁ t₁ → AuxNs564 C' f i 2 ξ₂ s₂ t₂ →
  κ = schemeNumberFieldRingHomDef_2 C' 2 ξ₂ s₂ t₂ / finrank F E - schemeNumberFieldRingHomDef_2 C' 2 ξ₁ s₁ t₁ / finrank F E → δ = schemeIdealLogDef f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | aux_sym_344 C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * aux_sym_344 C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : aux_sym_344 C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : aux_sym_344 C l ≠ 0), (aux_sym_358 C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : aux_sym_344 C l ≠ 0), ((2 * g + 1) / (g - 1) * aux_sym_358 C l + ε) * N l + A

def AuxNs377 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A, finrankIdealLogDef_2 g d ε A

def numberFieldDef_133 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → AuxNs2369 F), ∀ C : AuxNs2369 F, C.aux_sym_2928 = g → (∀ l, aux_sym_344 C l ≠ 0 → schemeLocalRingDef_3 C l m) →
    ∃ j, C.auxDef_247 (T j)

def AuxNs5070 : Prop := ∀ m : ℕ, ∃ (C : AuxNs2369 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.aux_sym_2928 ∧ aux_sym_344 C l ≠ 0 ∧
  schemeLocalRingDef_3 C l m

end aux_sym_5167.AuxNs6225.aux_sym_956
