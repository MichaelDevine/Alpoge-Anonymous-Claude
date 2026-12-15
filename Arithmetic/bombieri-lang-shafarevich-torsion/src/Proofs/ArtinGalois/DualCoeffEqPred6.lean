module
public import Proofs.ArtinGalois.DualBaseArtinGaloisStruct462

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Module NumberField IsDedekindDomain Neron
open scoped NNReal ENNReal nonZeroDivisors

def IsCoeffEqPred6 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (σ : L →+* ℂ) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨅ (m : AbelianHeightsNs168 L F g) (_ : (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j), m.IsCoeffNormSumEqPred σ

section
variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ}

def LinearRecurrenceNs (φ : F) (x : Fin g → F) : Prop :=
  LinearRecurrenceNs4 ArtinGaloisStruct462 x ∧ φ ≠ 0 ∧ ∀ σ : ArtinGaloisStruct462 →+* ℂ, 0 < IsCoeffEqPred6 σ φ x ∧ IsCoeffEqPred6 σ φ x < ⊤

def CombinatoricsGraphNs90 (φ : F) (x : Fin g → F) : Prop := ∃ (c : ArtinGaloisStruct462) (𝒮 : Finset (Finset F)), c ≠ 0 ∧
  (∀ O : ValuationSubring F, ∃ S ∈ 𝒮, ∀ a ∈ S, a ∈ O) ∧
    ∀ S ∈ 𝒮, RegularOn ArtinGaloisStruct462 (S : Set F) (sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 F c * φ) x)
end

def SchemesCurvesNs520 {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F] (a : L →+* ArtinGaloisStruct462)
    (ψ : K →+* F) : Prop := IsCompositum a (algebraMap L K) (algebraMap ArtinGaloisStruct462 F) ψ

def ArtinGaloisDefsNs6.WittSubspaceWeightNs2 (s : ArtinGaloisDefsNs6) {L : Type} [Field L] [NumberField L] (a : L →+* ArtinGaloisStruct462) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ c, s.v (a c) ≤ 1 ↔ w.valuation L c ≤ 1

structure CoreArithmeticNs2220 (E H : Type) [Field E] [Algebra ArtinGaloisStruct462 E] [AddCommGroup H] where
  t : H → E ≃ₐ[ArtinGaloisStruct462] E
  H₀ : AddSubgroup H
  r : H → E
  combinatorics_graph_eq_lem_3012 : ∀ a b x, t (a + b) x = t a (t b x)
  faithful : ∀ a, (∀ x, t a x = x) → a = 0
  artin_galois_exists_lem_342 : ∀ m, r m ≠ 0
  prop_fld_1844 : ∀ m m', ∃ c : ArtinGaloisStruct462, r (m + m') = c • (r m' * t m' (r m))
  const : ∀ l ∈ H₀, r l ∈ Set.range (algebraMap ArtinGaloisStruct462 E)
  left : ∀ l ∈ H₀, (∀ m, t l (r m) = r m) → l = 0
  right : ∀ m, (∀ l ∈ H₀, t l (r m) = r m) → m ∈ H₀

namespace CoreArithmeticNs2220
variable {E H : Type} [Field E] [Algebra ArtinGaloisStruct462 E] [AddCommGroup H] (Θ : CoreArithmeticNs2220 E H)

def IsArtinGaloisIffPred54 (G G' : AddSubgroup H) : Prop := G ≤ Θ.H₀ ∧ ∀ m, m ∈ G' ↔ ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m

def IsArtinGaloisIffPred44 (G : AddSubgroup H) {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] (j : F →ₐ[ArtinGaloisStruct462] E) : Prop :=
  ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x

def MatrixLinearNs1238 {Φ : Type} [Field Φ] [Algebra ArtinGaloisStruct462 Φ] (i₁ i₂ μ : E →ₐ[ArtinGaloisStruct462] Φ) : Prop :=
  IsArtinGaloisPropPred150 i₁ i₂ ∧ ∀ (τ : Φ ≃ₐ[ArtinGaloisStruct462] Φ) a b, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
    ∀ x, τ (μ x) = μ (Θ.t (a + b) x)

def ArtinGaloisStruct6 : Prop := ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra ArtinGaloisStruct462 Φ) (i₁ i₂ μ : E →ₐ[ArtinGaloisStruct462] Φ), Θ.MatrixLinearNs1238 i₁ i₂ μ
end CoreArithmeticNs2220

def ArtinGaloisStruct640 (P : ∀ (E H : Type) [Field E] [Algebra ArtinGaloisStruct462 E] [AddCommGroup H], CoreArithmeticNs2220 E H → Prop) : Prop :=
  ∀ (E H : Type) [Field E] [Algebra ArtinGaloisStruct462 E] [AddCommGroup H] [Finite H] (Θ : CoreArithmeticNs2220 E H), P E H Θ

def IsArtinGaloisPropPred34 (P : ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F],
    (L →+* ArtinGaloisStruct462) → (K →+* F) → Prop) : Prop := ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field F] [Algebra ArtinGaloisStruct462 F] (a : L →+* ArtinGaloisStruct462) (ψ : K →+* F), SchemesCurvesNs520 a ψ → P L K F a ψ

def IsArtinGaloisPropPred22 (P : ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra ArtinGaloisStruct462 (E j)] (F : Type)
    [Field F] [Algebra ArtinGaloisStruct462 F] (g G : ℕ), (∀ j, E j) → (∀ j, Fin g → E j) → F → (Fin G → F) → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra ArtinGaloisStruct462 (E j)] (F : Type) [Field F]
    [Algebra ArtinGaloisStruct462 F] (i : ∀ j, E j →ₐ[ArtinGaloisStruct462] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (φ : ∀ j, E j) (x : ∀ j, Fin g → E j),
    PolynomialRingsNs88 i → IntermediateField.adjoin ArtinGaloisStruct462 (⋃ j, Set.range (i j)) = ⊤ → (∀ j, LinearRecurrenceNs4 ArtinGaloisStruct462 (x j)) →
    (∀ j, φ j ≠ 0) → P J E F g G φ x (∏ j, i j (φ j)) fun n => i _ (x (e n).1 (e n).2)

def IsPrimeSpectrumPropPred16 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : AbelianHeightsNs168 L K g)
    (Q : ∀ (L' : Type) [Field L'] [NumberField L'], (L →+* L') → HeightOneSpectrum (𝓞 L') → L' → Prop) : Prop :=
  Eventually2 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w',
      ∀ c ∈ smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K'), Q L' j w' c

def IsPrimeCardExistsPred : Prop := ArtinGaloisStruct640 fun _ H _ _ _ Θ => (∀ G ≤ Θ.H₀, ∃ G', Θ.IsArtinGaloisIffPred54 G G') ∧ Θ.IsArtinGaloisIffPred54 Θ.H₀ Θ.H₀ ∧
  (∀ G G', Θ.IsArtinGaloisIffPred54 G G' → Θ.H₀ ≤ G' ∧ Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G) ∧
  ∀ (G₀ G₁ G₀' val_fld_2232 : AddSubgroup H) (l : ℕ), Θ.IsArtinGaloisIffPred54 G₀ G₀' → Θ.IsArtinGaloisIffPred54 G₁ val_fld_2232 → G₀ ≤ G₁ → l.Prime →
    G₀.relIndex G₁ = l → val_fld_2232 ≤ G₀' ∧ val_fld_2232.relIndex G₀' = l ∧ ∃ a ∈ G₁, ∃ b ∈ G₀', ∃ ζ : ArtinGaloisStruct462, IsPrimitiveRoot ζ l ∧
      Θ.t a (Θ.r b) = ζ • Θ.r b

def ArtinGaloisNs612 : Prop := ArtinGaloisStruct640 fun E H _ _ _ Θ =>
  (∀ G, ∃ F : IntermediateField ArtinGaloisStruct462 E, Θ.IsArtinGaloisIffPred44 G F.val) ∧ IsArtinGaloisPropPred102 fun F' F _ _ _ _ _ _ =>
    ∀ (G G' : AddSubgroup H) (j : F →ₐ[ArtinGaloisStruct462] E) (j' : F' →ₐ[ArtinGaloisStruct462] E), G ≤ G' → Θ.IsArtinGaloisIffPred44 G j → Θ.IsArtinGaloisIffPred44 G' j' →
      (∀ x, j (algebraMap F' F x) = j' x) → FiniteDimensional F' F ∧ finrank F' F = G.relIndex G' ∧
        ∀ a ∈ G', ∃ σ : F ≃ₐ[F'] F, ∀ x, j (σ x) = Θ.t a (j x)

def MatrixLinearNs658 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra ArtinGaloisStruct462 F₁] [Algebra ArtinGaloisStruct462 F₂]
  [Algebra ArtinGaloisStruct462 F] (i₁ : F₁ →ₐ[ArtinGaloisStruct462] F) (i₂ : F₂ →ₐ[ArtinGaloisStruct462] F), IsArtinGaloisPropPred150 i₁ i₂ →
    ∀ (σ₁ : F₁ ≃ₐ[ArtinGaloisStruct462] F₁) (σ₂ : F₂ ≃ₐ[ArtinGaloisStruct462] F₂),
      ∃! τ : F ≃ₐ[ArtinGaloisStruct462] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x)

def ArtinGaloisNs2786 : Prop := ArtinGaloisStruct640 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ]
  (i₁ i₂ : E →ₐ[ArtinGaloisStruct462] Φ) (G G' : AddSubgroup H) (y : Φ), IsArtinGaloisPropPred150 i₁ i₂ → (∀ (τ : Φ ≃ₐ[ArtinGaloisStruct462] Φ), ∀ a ∈ G, ∀ b ∈ G',
    (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y) →
    y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x})

def MatrixLinearNs490 : Prop := ArtinGaloisStruct640 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ]
  (i₁ i₂ μ : E →ₐ[ArtinGaloisStruct462] Φ) (G G' : AddSubgroup H), Θ.MatrixLinearNs1238 i₁ i₂ μ → Θ.IsArtinGaloisIffPred54 G G' → ∃ β : Φ, β ≠ 0 ∧
    ∀ (τ : Φ ≃ₐ[ArtinGaloisStruct462] Φ), ∀ a ∈ G, ∀ b ∈ G', (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
      τ β * μ (Θ.r b) = β * i₂ (Θ.r b)

def ArtinGaloisGroupNs : Prop := ArtinGaloisStruct640 fun E H _ _ _ Θ => Θ.ArtinGaloisStruct6 → ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂]
  [Algebra ArtinGaloisStruct462 F₁] [Algebra ArtinGaloisStruct462 F₂] (j₁ : F₁ →ₐ[ArtinGaloisStruct462] E) (j₂ : F₂ →ₐ[ArtinGaloisStruct462] E) (G₀ G₁ G₀' val_fld_2232 : AddSubgroup H)
  (a b : H) (ζ : ArtinGaloisStruct462) (σ₁ : F₁ ≃ₐ[ArtinGaloisStruct462] F₁) (σ₂ : F₂ ≃ₐ[ArtinGaloisStruct462] F₂), Θ.IsArtinGaloisIffPred54 G₀ G₀' → Θ.IsArtinGaloisIffPred54 G₁ val_fld_2232 → G₀ ≤ G₁ →
  a ∈ G₁ → b ∈ G₀' → Θ.t a (Θ.r b) = ζ • Θ.r b → Θ.IsArtinGaloisIffPred44 G₀ j₁ → Θ.IsArtinGaloisIffPred44 val_fld_2232 j₂ →
  (∀ x, j₁ (σ₁ x) = Θ.t a (j₁ x)) → (∀ x, j₂ (σ₂ x) = Θ.t b (j₂ x)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F) (i₁ : F₁ →ₐ[ArtinGaloisStruct462] F) (i₂ : F₂ →ₐ[ArtinGaloisStruct462] F) (σ τ : F ≃ₐ[ArtinGaloisStruct462] F)
      (y : F), IsArtinGaloisPropPred150 i₁ i₂ ∧ (∀ x, σ (i₁ x) = i₁ (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂ x) ∧ (∀ x, τ (i₁ x) = i₁ x) ∧
      (∀ x, τ (i₂ x) = i₂ (σ₂ x)) ∧ y ≠ 0 ∧ σ (τ y) * y = algebraMap ArtinGaloisStruct462 F ζ * (σ y * τ y)

def ArtinGaloisNs52 : Prop := ArtinGaloisStruct640 fun E H _ _ _ Θ => Θ.ArtinGaloisStruct6 → IsArtinGaloisPropPred102 fun F' F _ _ _ _ _ _ =>
  ∀ (G G' : AddSubgroup H) (j : F →ₐ[ArtinGaloisStruct462] E) (j' : F' →ₐ[ArtinGaloisStruct462] E) (s : ArtinGaloisDefsNs6) (g : ℕ) (φ : F') (x : Fin g → F'),
    Θ.IsArtinGaloisIffPred54 G G' → Θ.IsArtinGaloisIffPred44 G j → Θ.IsArtinGaloisIffPred44 G' j' → (∀ y, j (algebraMap F' F y) = j' y) →
      s.v (G.relIndex Θ.H₀) * artinGaloisDef_1520 s φ x ≤ artinGaloisDef_1520 s (algebraMap F' F φ) (algebraMap F' F ∘ x)

def ArtinGaloisNs1014 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ),
  (∀ m : AbelianHeightsNs168 L F g, LinearRecurrenceNs4 L (fun j => (m.coord j : F)) ∧
    ∀ σ, IsCoeffEqPred6 σ (m.coeff : F) (fun j => (m.coord j : F)) = m.IsCoeffNormSumEqPred σ) ∧
  ∀ (φ : F) (x : Fin g → F), LinearRecurrenceNs4 L x → φ ≠ 0 →
    (∃ m : AbelianHeightsNs168 L F g, (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j) ∧
    ∀ (σ : L →+* ℂ) (c : L), c ≠ 0 → IsCoeffEqPred6 σ (algebraMap L F c * φ) x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * IsCoeffEqPred6 σ φ x

def CombinatoricsGraphNs574 : Prop := IsArtinGaloisPropPred102 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (φ : E) (x : Fin g → E),
  FiniteDimensional E F → LinearRecurrenceNs4 ArtinGaloisStruct462 x → φ ≠ 0 → LinearRecurrenceNs4 ArtinGaloisStruct462 (algebraMap E F ∘ x) ∧ ∀ σ : ArtinGaloisStruct462 →+* ℂ,
    IsCoeffEqPred6 σ (algebraMap E F φ) (algebraMap E F ∘ x) = finrank E F * IsCoeffEqPred6 σ φ x

def ArtinGaloisNs2996 : Prop := IsArtinGaloisPropPred22 fun _ _ _ _ _ _ _ _ _ _ _ _ _ y => LinearRecurrenceNs4 ArtinGaloisStruct462 y

def ArtinGaloisNs1040 : Prop := IsArtinGaloisPropPred22 fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => ∀ σ : ArtinGaloisStruct462 →+* ℂ,
  (∀ j, IsCoeffEqPred6 σ (φ j) (x j) < ⊤) → IsCoeffEqPred6 σ ψ y = ∏ j, IsCoeffEqPred6 σ (φ j) (x j)

def PolynomialRingsModelNs : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K),
  (LinearRecurrenceNs4 L x ↔ LinearRecurrenceNs4 ArtinGaloisStruct462 (ψ ∘ x)) ∧ (LinearRecurrenceNs4 L x → φ ≠ 0 → ∀ σ : ArtinGaloisStruct462 →+* ℂ,
    IsCoeffEqPred6 σ (ψ φ) (ψ ∘ x) = IsCoeffEqPred6 (σ.comp a) φ x)

def CoreArithmeticNs3562 : Prop := (∀ (E F : Type) [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] (i : E →ₐ[ArtinGaloisStruct462] F) (g : ℕ)
  (φ : E) (x : Fin g → E) (φ' : F) (x' : Fin g → F) (c : ArtinGaloisStruct462), CombinatoricsGraphNs90 φ x →
    sum_eq_lem_32 ArtinGaloisStruct462 φ' x' = sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 F c * i φ) (i ∘ x) → CombinatoricsGraphNs90 φ' x') ∧
  IsArtinGaloisPropPred22 fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, CombinatoricsGraphNs90 (φ j) (x j)) → CombinatoricsGraphNs90 ψ y

def AbelianHeightsValuesNs2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : L →+* ArtinGaloisStruct462),
  (∀ w, ∃ s : ArtinGaloisDefsNs6, s.WittSubspaceWeightNs2 a w) ∧ (∀ s : ArtinGaloisDefsNs6, ∃ w, s.WittSubspaceWeightNs2 a w) ∧ (∀ σ : L →+* ℂ, ∃ τ : ArtinGaloisStruct462 →+* ℂ, τ.comp a = σ) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L'), ∃ a' : L' →+* ArtinGaloisStruct462, a'.comp b = a

def ArtinGaloisNs1702 : Prop := IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ a ψ =>
  (∀ (S : Finset F) (C : Finset ArtinGaloisStruct462), ∃ L₁ : IntermediateField ℚ ArtinGaloisStruct462, FiniteDimensional ℚ L₁ ∧ (C : Set ArtinGaloisStruct462) ⊆ L₁ ∧
    Set.range a ⊆ L₁ ∧ (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap ArtinGaloisStruct462 F '' L₁)) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L') (a' : L' →+* ArtinGaloisStruct462), a'.comp b = a →
    (∃ (K' : Type) (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K'),
      IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) ∧
    ∀ (K' : Type) [Field K'] [Algebra L' K'] [Algebra K K'],
      IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → ∃ ψ' : K' →+* F, SchemesCurvesNs520 a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧
        ψ'.fieldRange = Subfield.closure (Set.range ψ ∪ algebraMap ArtinGaloisStruct462 F '' Set.range a')

def AbelianHeightsNs526 : Prop := IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ArtinGaloisDefsNs6) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K), s.WittSubspaceWeightNs2 a w → IsChart w O T → LinearRecurrenceNs4 L T →
    ∃ v : Valuation F ℝ≥0, CoreArithmeticNs1794 s v ∧ IsFrame v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def ArtinGaloisNs170 : Prop := IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0)
  (T : Fin g → F) (φ : F), ArtinGaloisStruct134 s v T → ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K')
    (_ : Algebra L' K') (_ : Algebra K K') (b : L →+* L') (a' : L' →+* ArtinGaloisStruct462) (ψ' : K' →+* F) (w' : _)
    (O : Subalgebra (𝓞 L') K') (T' : Fin g → K') (φ' : K'),
    IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ SchemesCurvesNs520 a' ψ' ∧
      ψ'.comp (algebraMap K K') = ψ ∧ s.WittSubspaceWeightNs2 a' w' ∧ IsChart w' O T' ∧ ψ' ∘ T' = T ∧ ψ' φ' = φ ∧
      ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1

def ArtinGaloisNs546 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K)
  (I : FractionalIdeal (𝓞 L)⁰ L), LinearRecurrenceNs4 L x → I ≠ 0 → (I : Set L) = smoothMultipliers L (𝓞 L) (sum_eq_lem_32 L φ x) →
    ∀ s : ArtinGaloisDefsNs6, ∃ c ∈ I, 1 ≤ s.v (a c) * artinGaloisDef_1520 s (ψ φ) (ψ ∘ x)

def ArtinGaloisNs310 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g),
  ∃ S : Finset (HeightOneSpectrum (𝓞 L)), IsPrimeSpectrumPropPred16 m fun L' _ _ j w' c =>
    (∀ w ∈ S, ¬@IsAbovePlace L L' _ _ _ _ j.toAlgebra w w') → w'.valuation L' c ≤ 1

def AbelianHeightsNs254 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g) (s : ArtinGaloisDefsNs6) w
  (n : ℕ) (d : L), s.WittSubspaceWeightNs2 a w → 1 < s.v (a d) * artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ n → 0 < n →
    IsPrimeSpectrumPropPred16 m fun L' _ _ j w' c =>
      @IsAbovePlace L L' _ _ _ _ j.toAlgebra w w' → w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)

def AbelianHeightsNs360 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AbelianHeightsNs168 L K g) (J : FractionalIdeal (𝓞 L)⁰ L) (n : ℕ), J ≠ 0 → 0 < n → IsAbelianHeightsExistsPred228 m →
  (IsPrimeSpectrumPropPred16 m fun L' _ _ j w' c => ∃ d ∈ J, w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)) →
    IsAbelianHeightsEqPred10 m (-(Real.log (FractionalIdeal.absNorm J) / n +
      ∑ σ : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred σ).toReal / 2) / finrank ℚ L)

def AbelianHeightsNs366 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g)
  (J : FractionalIdeal (𝓞 L)⁰ L) (r : ℕ), J ≠ 0 → 0 < r → IsAbelianHeightsExistsPred228 m →
  (∀ s : ArtinGaloisDefsNs6, ∃ d ∈ J, 1 ≤ s.v (a d) * artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    IsAbelianHeightsEqPred10 m (-(Real.log (FractionalIdeal.absNorm J) / r +
      ∑ σ : L →+* ℂ, Real.log (m.IsCoeffNormSumEqPred σ).toReal / 2) / finrank ℚ L + 1)

def CoreArithmeticNs152 : Prop := IsArtinGaloisPropPred34 fun K E _ _ _ _ _ _ _ a ψ => IsArtinGaloisPropPred34 fun L E' _ _ _ _ _ _ _ b ψ' =>
  ∀ (g g' r : ℕ) (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g') (c : ArtinGaloisStruct462) (H : ℝ), 0 < r → c ≠ 0 → m.Regular2 →
    m'.Regular2 → IsAbelianHeightsExistsPred228 m → (∀ s : ArtinGaloisDefsNs6, s.v c * artinGaloisDef_1520 s (ψ' m'.coeff) (fun j => ψ' (m'.coord j)) ≤
      artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    (∀ σ : ArtinGaloisStruct462 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * m'.IsCoeffNormSumEqPred (σ.comp b) ≤ m.IsCoeffNormSumEqPred (σ.comp a) ^ r) →
      IsAbelianHeightsEqPred10 m' H → IsAbelianHeightsEqPred10 m (H / r + 1)

def ArtinGaloisNs2388 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g),
  CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) → IsAbelianHeightsExistsPred228 m

end Arithmetic2.AbelianHeights.Dual
