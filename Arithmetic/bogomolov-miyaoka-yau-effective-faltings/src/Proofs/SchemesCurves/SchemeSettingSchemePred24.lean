import Proofs.SchemesCurves.SchemeSettingChart

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing

def IsSchemePropPred24 (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : SmoothCurve F)
    (C' : SmoothCurve E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurve F)
    (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    IsSchemesCurvesEqPred p → P C C' f i

def RankEq : Prop := IsSchemePropPred24 fun {_ E} _ _ _ _ _ C C' _ f i => IsModel C' f i → 2 ≤ C.genus →
  finrank (𝓞 E) (CardStruct C' f i 1) = C.genus ∧ ∀ m ≥ 2, finrank (𝓞 E) (CardStruct C' f i m) = (2 * m - 1) * (C.genus - 1)

def FibreIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i ↔
    IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap A E))) ∧ IsProper f ∧ Flat f ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
        ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0

def BoundsWith (g d : ℕ) (ε A : ℝ) : Prop := IsSchemePropPred24 fun {F E} _ _ _ _ _ C C' _ f i => finrank ℚ F ≤ d → C.genus = g →
  IsStable C' f i → ∀ (n₁ n₂ : ℕ) (ξ₁ : Fin n₁ → CardStruct C' f i 1) (ξ₂ : Fin n₂ → CardStruct C' f i 2) s₁ s₂ t₁ t₂ (κ δ Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), IsFrame C' f i 1 ξ₁ s₁ t₁ → IsFrame C' f i 2 ξ₂ s₂ t₂ →
  κ = schemeDef_254 C' 2 ξ₂ s₂ t₂ / finrank F E - schemeDef_254 C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E →
  Δ = Real.log |(discr F : ℝ)| → (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) → {l | nu_2 C l ≠ 0}.Finite ∧
    κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu_2 C l)).toNat * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu_2 C l ≠ 0), N l) + A ∧
    κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu_2 C l ≠ 0), (tau_2 C l + ε) * N l + A ∧
    δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu_2 C l ≠ 0), ((2 * g + 1) / (g - 1) * tau_2 C l + ε) * N l + A

def CoreArithmeticNs190 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A, BoundsWith g d ε A

def SchemesCurvesStruct182 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → SmoothCurve F), ∀ C : SmoothCurve F, C.genus = g → (∀ l, nu_2 C l ≠ 0 → IsIdealSchemeExistsPred C l m) →
    ∃ j, C.IsSubmoduleExistsPred4 (T j)

def ArtinGaloisNs2320 : Prop := ∀ m : ℕ, ∃ (C : SmoothCurve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus ∧ nu_2 C l ≠ 0 ∧
  IsIdealSchemeExistsPred C l m

end Arithmetic2.Parshin.SchemeSetting
