module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual IntermediateField
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 Ω] {g : ℕ}

abbrev mvpolyPolyDerivDef_50 (w : Valuation Ω ℝ≥0) (a : F →ₐ[ArtinGaloisStruct462] Ω) : Valuation F ℝ≥0 := w.comap (a : F →+* Ω)

def PolynomialRingsNs102 (a : F →ₐ[ArtinGaloisStruct462] Ω) (b : E →ₐ[ArtinGaloisStruct462] Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependent ArtinGaloisStruct462 x → LinearIndependent E (a ∘ x)

def IsArtinGaloisExistsPred20 (s : ArtinGaloisDefsNs6) (w : Valuation Ω ℝ≥0) : Prop := (∀ c, w (algebraMap ArtinGaloisStruct462 Ω c) = s.v c) ∧ ∀ x, ∃ c, w x = s.v c

def IsArtinGaloisEqPred516 (b : E →ₐ[ArtinGaloisStruct462] Ω) (w : Valuation Ω ℝ≥0) (t : Fin g → Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ArtinGaloisNs1820 (mvpolyPolyDerivDef_50 w b) w t

def WittSubspaceNs64 (s : ArtinGaloisDefsNs6) (w : Valuation Ω ℝ≥0) (a : F →ₐ[ArtinGaloisStruct462] Ω) (b : E →ₐ[ArtinGaloisStruct462] Ω) : Prop := ∀ (n : ℕ) (x : Fin n → F),
  (∀ c : Fin n → ArtinGaloisStruct462, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) →
    ∀ e : Fin n → E, w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i))

def IsArtinGaloisExistsPred214 (s : ArtinGaloisDefsNs6) (g : ℕ) (v : Valuation F ℝ≥0) : Prop := ∃ T : Fin g → F, ArtinGaloisStruct134 s v T

def ArtinGaloisNs2500 (w : Valuation Ω ℝ≥0) (K S : Set Ω) : Prop :=
  ∀ x ∈ K, w x ≤ 1 → ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, w b = 1 ∧ x * b = a

def CombinatoricsGraphNs372 (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (K : Subfield F) (π : ArtinGaloisStruct462) : Prop :=
  algebraMap ArtinGaloisStruct462 F π ∈ K ∧ π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

def IsArtinGaloisExistsPred114 (s : ArtinGaloisDefsNs6) (L : Subfield ArtinGaloisStruct462) : Prop := ∀ c, s.v c ≤ 1 → ∃ d ∈ L, s.v (c - d) < 1

structure PointBounds (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] where
  P : ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω], AddCommGrpCat.{0}
  map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'], (Ω →ₐ[ArtinGaloisStruct462] Ω') → P Ω →+ P Ω'
  pt : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω], (F →ₐ[ArtinGaloisStruct462] Ω) → P Ω
  injective : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (a b : F →ₐ[ArtinGaloisStruct462] Ω), pt a = pt b → a = b
  map_pt : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω')
    (a : F →ₐ[ArtinGaloisStruct462] Ω), map l (pt a) = pt (l.comp a)
  add : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (a b : F →ₐ[ArtinGaloisStruct462] Ω), PolynomialRingsNs102 a b →
    ∃ c, pt c = pt a + pt b ∧ PolynomialRingsNs102 c b
  neg : ∃ ι : F →ₐ[ArtinGaloisStruct462] F, pt ι = -pt (AlgHom.id ArtinGaloisStruct462 F)

def IsMatrixMatrixExistsPred26 (a b : F →ₐ[ArtinGaloisStruct462] Ω) (φ : F) (x : Fin g → F) : ⋀[Ω]^(g + g) Ω[Ω⁄ArtinGaloisStruct462] :=
  sum_eq_lem_32 ArtinGaloisStruct462 (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x))

def PointBounds.ArtinGaloisStruct658 (G : PointBounds F) (P : ∀ (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ] (_ _ _ : F →ₐ[ArtinGaloisStruct462] Φ), Prop) : Prop :=
  ∀ (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ] (a b c : F →ₐ[ArtinGaloisStruct462] Φ), IsArtinGaloisPropPred150 a b → G.pt c = G.pt a + G.pt b → P Φ a b c

def PointBounds.IsMatrixLinearNeZeroPred2 (G : PointBounds F) (φ : F) (x : Fin g → F) : Prop := LinearRecurrenceNs4 ArtinGaloisStruct462 x ∧ φ ≠ 0 ∧
  G.ArtinGaloisStruct658 fun _ _ _ a b c => IsMatrixMatrixExistsPred26 c b φ x = IsMatrixMatrixExistsPred26 a b φ x ∨ IsMatrixMatrixExistsPred26 c b φ x = -IsMatrixMatrixExistsPred26 a b φ x

def IsArtinGaloisPropPred62 (P : ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 Ω],
    (F →ₐ[ArtinGaloisStruct462] Ω) → (E →ₐ[ArtinGaloisStruct462] Ω) → ArtinGaloisDefsNs6 → Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 Ω] a b s w,
    IsArtinGaloisExistsPred20 s w → P F E Ω a b s w

def ArtinGaloisNs2030 : Prop := ∀ (k F E Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (a : F →ₐ[k] Ω) (g : ℕ) (T : Fin g → F),
  Algebra.IsSeparable (adjoin k (Set.range T)) F → AlgebraicIndependent E (a ∘ T) →
    ∀ (n : ℕ) (x : Fin n → F), LinearIndependent k x → LinearIndependent E (a ∘ x)

def ConvexMeasurePiNs : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E],
  (∀ (g : ℕ) (T : Fin g → F), LinearRecurrenceNs4 ArtinGaloisStruct462 T → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra ArtinGaloisStruct462 Φ) (i₁ : F →ₐ[ArtinGaloisStruct462] Φ)
    (i₂ : E →ₐ[ArtinGaloisStruct462] Φ), IsArtinGaloisPropPred150 i₁ i₂) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (a : F →ₐ[ArtinGaloisStruct462] Ω)
  (b : E →ₐ[ArtinGaloisStruct462] Ω), (PolynomialRingsNs102 a b → PolynomialRingsNs102 b a) ∧
    (IsArtinGaloisPropPred150 a b ↔ PolynomialRingsNs102 a b ∧ adjoin ArtinGaloisStruct462 (Set.range a ∪ Set.range b) = ⊤) ∧
    ∀ (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ] (i₁ : F →ₐ[ArtinGaloisStruct462] Φ) (i₂ : E →ₐ[ArtinGaloisStruct462] Φ), IsArtinGaloisPropPred150 i₁ i₂ → PolynomialRingsNs102 a b →
      ∃ l : Φ →ₐ[ArtinGaloisStruct462] Ω, l.comp i₁ = a ∧ l.comp i₂ = b

def ArtinGaloisNs622 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (y : F), ConvexMeasureNs2102 E v y →
  ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}),
    ∃ b ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}), v b = 1 ∧ x * b = a

def IsAbsExistsPred186 : Prop := ArtinGaloisStruct556 fun F _ _ s v => (CoreArithmeticNs1794 s v → IsArtinGaloisExistsPred20 s v) ∧ ∀ g, IsArtinGaloisExistsPred214 s g v →
  ∃ S : Finset F, (∀ x ∈ S, v x ≤ 1) ∧ ArtinGaloisNs2500 v Set.univ (S ∪ algebraMap ArtinGaloisStruct462 F '' {c | s.v c ≤ 1})

def ArtinGaloisNs2838 : Prop := IsArtinGaloisPropPred62 fun F _ _ _ _ _ _ _ _ a b s w => ∀ (g : ℕ) (T : Fin g → F),
  IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w a) → IsArtinGaloisEqPred516 b w (a ∘ T) → WittSubspaceNs64 s w a b

def IsArtinGaloisEqPred776 : Prop := IsArtinGaloisPropPred62 fun F _ _ _ _ _ _ _ _ a b s w => WittSubspaceNs64 s w a b → WittSubspaceNs64 s w b a ∧
  (∀ (g : ℕ) (T : Fin g → F), ArtinGaloisNs1820 s.v (mvpolyPolyDerivDef_50 w a) T → IsArtinGaloisEqPred516 b w (a ∘ T)) ∧
  ∀ g, IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w a) → PolynomialRingsNs102 a b

def FreeRing : Prop := IsArtinGaloisPropPred62 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g, IsArtinGaloisPropPred150 a b → IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w a) →
  WittSubspaceNs64 s w a b → ArtinGaloisNs2500 w Set.univ (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ∧
    (CoreArithmeticNs1794 s (mvpolyPolyDerivDef_50 w b) → CoreArithmeticNs1794 s w)

def IsArtinGaloisEqPred954 : Prop := IsArtinGaloisPropPred62 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g w', IsArtinGaloisExistsPred20 s w' → IsArtinGaloisPropPred150 a b →
  IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w a) → WittSubspaceNs64 s w a b → WittSubspaceNs64 s w' a b → mvpolyPolyDerivDef_50 w' a = mvpolyPolyDerivDef_50 w a → mvpolyPolyDerivDef_50 w' b = mvpolyPolyDerivDef_50 w b → w' = w

def ArtinGaloisStruct34 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E]
  [Algebra ArtinGaloisStruct462 Ω] (a : F →ₐ[ArtinGaloisStruct462] Ω) (b : E →ₐ[ArtinGaloisStruct462] Ω) s g v u, IsArtinGaloisPropPred150 a b → IsArtinGaloisExistsPred214 s g v → IsArtinGaloisExistsPred20 s u →
    ∃ w, IsArtinGaloisExistsPred20 s w ∧ mvpolyPolyDerivDef_50 w a = v ∧ mvpolyPolyDerivDef_50 w b = u ∧ WittSubspaceNs64 s w a b

def ArtinGaloisNs626 : Prop := IsArtinGaloisPropPred62 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  IsArtinGaloisPropPred150 a b → CoreArithmeticNs1794 s w → ArtinGaloisStruct134 s (mvpolyPolyDerivDef_50 w a) T → ArtinGaloisStruct134 s (mvpolyPolyDerivDef_50 w b) T' →
    (WittSubspaceNs64 s w a b ↔ IsFrame w (Fin.append (a ∘ T) (b ∘ T')))

def ArtinGaloisNs1834 : Prop := IsArtinGaloisPropPred62 fun F E Ω _ _ _ _ _ _ b e s w => ∀ (g : ℕ) (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ]
  (i₁ i₂ c : F →ₐ[ArtinGaloisStruct462] Φ) (l : Φ →ₐ[ArtinGaloisStruct462] Ω) (u : F →ₐ[ArtinGaloisStruct462] E), IsArtinGaloisPropPred150 i₁ i₂ → l.comp i₁ = e.comp u →
  l.comp i₂ = b → IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w b) → IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w (l.comp c)) → WittSubspaceNs64 s w b e →
    WittSubspaceNs64 s (mvpolyPolyDerivDef_50 w l) c i₁ → WittSubspaceNs64 s w (l.comp c) e

def SchemesCurvesNs20 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Φ] (a b c : F →ₐ[ArtinGaloisStruct462] Φ)
  s (w : Valuation Φ ℝ≥0) (g : ℕ) (φ : F) (x : Fin g → F) (t₁ t₂ : ℝ≥0), IsArtinGaloisPropPred150 a b → IsArtinGaloisPropPred150 c b → LinearRecurrenceNs4 ArtinGaloisStruct462 x →
  φ ≠ 0 → IsMatrixMatrixExistsPred26 c b φ x = IsMatrixMatrixExistsPred26 a b φ x ∨ IsMatrixMatrixExistsPred26 c b φ x = -IsMatrixMatrixExistsPred26 a b φ x → CoreArithmeticNs1794 s w → WittSubspaceNs64 s w a b →
  IsArtinGaloisExistsPred332 s (mvpolyPolyDerivDef_50 w a) (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t₁ → IsArtinGaloisExistsPred332 s (mvpolyPolyDerivDef_50 w b) (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t₂ →
    ∃ t₃, IsArtinGaloisExistsPred332 s (mvpolyPolyDerivDef_50 w c) (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t₃ ∧ t₁ ≤ t₃ ∧ (WittSubspaceNs64 s w c b ↔ t₃ = t₁)

def CoreArithmeticNs392 : Prop := IsArtinGaloisPropPred62 fun F E _ _ _ _ _ _ _ a b s w => ∀ (L : Subfield ArtinGaloisStruct462) (K₁ : Subfield F)
  (K₂ : Subfield E) (π π₂ : ArtinGaloisStruct462), WittSubspaceNs64 s w a b → IsArtinGaloisExistsPred114 s L → π ∈ L → (∀ c ∈ L, algebraMap ArtinGaloisStruct462 F c ∈ K₁) →
  (∀ c ∈ L, algebraMap ArtinGaloisStruct462 E c ∈ K₂) → CombinatoricsGraphNs372 s (mvpolyPolyDerivDef_50 w a) K₁ π → CombinatoricsGraphNs372 s (mvpolyPolyDerivDef_50 w b) K₂ π₂ →
    CombinatoricsGraphNs372 s w (Subfield.closure (a '' K₁ ∪ b '' K₂)) π₂ ∧ ArtinGaloisNs2500 w (Subfield.closure (a '' K₁ ∪ b '' K₂))
      (a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1})

def ArtinGaloisCoreNs2 : Prop := ∀ s : ArtinGaloisDefsNs6, ∃ L : Subfield ArtinGaloisStruct462, IsArtinGaloisExistsPred114 s L ∧ ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F]
  (v : Valuation F ℝ≥0) K π, (∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c) → CombinatoricsGraphNs372 s v K π →
    CombinatoricsGraphNs372 s v (Subfield.closure (K ∪ algebraMap ArtinGaloisStruct462 F '' L)) π

def IsArtinGaloisExistsPred46 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ v' (S : Finset F) (C : Finset ArtinGaloisStruct462), CoreArithmeticNs1794 s v →
  CoreArithmeticNs1794 s v' → ∃ (L : Subfield ArtinGaloisStruct462) (π : ArtinGaloisStruct462), IsArtinGaloisExistsPred114 s L ∧ π ∈ L ∧ (C : Set ArtinGaloisStruct462) ⊆ L ∧
    CombinatoricsGraphNs372 s v (Subfield.closure (S ∪ algebraMap ArtinGaloisStruct462 F '' L)) π ∧
    CombinatoricsGraphNs372 s v' (Subfield.closure (S ∪ algebraMap ArtinGaloisStruct462 F '' L)) π

def ArtinGaloisNs1988 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (φ : F) (x : Fin g → F) (L : Subfield ArtinGaloisStruct462)
  (K : Subfield F) (π : ArtinGaloisStruct462) (t : ℝ≥0), IsArtinGaloisExistsPred114 s L → π ∈ L → (∀ c ∈ L, algebraMap ArtinGaloisStruct462 F c ∈ K) → CombinatoricsGraphNs372 s v K π →
  adjoin ArtinGaloisStruct462 (K : Set F) = ⊤ → φ ∈ K → (∀ i, x i ∈ K) → LinearRecurrenceNs4 ArtinGaloisStruct462 x → φ ≠ 0 → IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t →
    ∃ n : ℤ, t = s.v π ^ n

def ArtinGaloisStruct670 (P : ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F], PointBounds F → ArtinGaloisDefsNs6 → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] G s g, P F G s g

def IsArtinGaloisExistsPred8 : Prop := ArtinGaloisStruct670 fun F _ _ G _ g => ∀ (T : Fin g → F) (E Ψ : Type) [Field E] [Field Ψ]
  [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 Ψ] (c : F →ₐ[ArtinGaloisStruct462] Ψ) (e : E →ₐ[ArtinGaloisStruct462] Ψ) (a : F →ₐ[ArtinGaloisStruct462] E), LinearRecurrenceNs4 ArtinGaloisStruct462 T →
  IsArtinGaloisPropPred150 c e → ∃ τ : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ, (∀ y, τ (e y) = e y) ∧ IsArtinGaloisPropPred150 ((τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c) e ∧
    G.pt ((τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c) = G.pt c + G.pt (e.comp a)

def IsArtinGaloisExistsPred348 : Prop := ArtinGaloisStruct670 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) v v', G.IsMatrixLinearNeZeroPred2 φ x →
  artinGaloisDef_1520 s φ x < ⊤ → IsArtinGaloisExistsPred214 s g v → IsArtinGaloisExistsPred214 s g v' → ∃ (𝒞 : Set (Valuation F ℝ≥0)) (N : Valuation F ℝ≥0 → ℝ≥0),
    v ∈ 𝒞 ∧ v' ∈ 𝒞 ∧ (∀ y ∈ 𝒞, IsArtinGaloisExistsPred332 s y (sum_eq_lem_32 ArtinGaloisStruct462 φ x) (N y)) ∧ (∃ z ∈ 𝒞, ∀ y ∈ 𝒞, N y ≤ N z) ∧
    G.ArtinGaloisStruct658 fun _ _ _ a b c => ∀ w, CoreArithmeticNs1794 s w → WittSubspaceNs64 s w a b → mvpolyPolyDerivDef_50 w a ∈ 𝒞 → mvpolyPolyDerivDef_50 w b ∈ 𝒞 → mvpolyPolyDerivDef_50 w c ∈ 𝒞

def SchemesCurvesNs98 : Prop := ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring), IsArtinGaloisExistsPred214 s g v →
  IsArtinGaloisExistsPred20 s w → (∀ x, ι x = 0 ↔ v x < 1) →
  (∀ c h h', ι ⟨algebraMap ArtinGaloisStruct462 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap ArtinGaloisStruct462 Ω c, h'⟩) →
    ∃ a : F →ₐ[ArtinGaloisStruct462] Ω, mvpolyPolyDerivDef_50 w a = v ∧ ∀ x h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩

def PolynomialRingsNs2126 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Φ] (a b c : F →ₐ[ArtinGaloisStruct462] Φ) s
  (w : Valuation Φ ℝ≥0) (g : ℕ), IsArtinGaloisPropPred150 a b → IsArtinGaloisExistsPred20 s w → WittSubspaceNs64 s w a b → IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w a) →
  IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w c) → ¬WittSubspaceNs64 s w c b → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (w₀ : Valuation Ω ℝ≥0)
    (l l' : Φ →ₐ[ArtinGaloisStruct462] Ω), IsArtinGaloisExistsPred20 s w₀ ∧ mvpolyPolyDerivDef_50 w₀ l = w ∧ mvpolyPolyDerivDef_50 w₀ l' = w ∧ l'.comp b = l.comp b ∧
      (∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1) ∧ ∃ f, IsArtinGaloisEqPred516 (l.comp a) w₀ ![l' (a f)]

def MatrixLinearFieldNs2 : Prop := ArtinGaloisStruct556 fun Ψ _ _ s W => ∀ (τ : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) (ρ δ : ℝ≥0), IsArtinGaloisExistsPred20 s W → ρ < 1 → 0 < δ →
  (∀ f, W (τ f - f) ≤ ρ * W f) → ∃ n₀, ∀ n ≥ n₀, ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ δ * W f

def PointBounds.ArtinGaloisNs30 (G : PointBounds F) (s : ArtinGaloisDefsNs6) (g : ℕ) (w₀ : Valuation Ω ℝ≥0) (h : G.P Ω) : Prop :=
  ∃ (Ψ : Type) (_ : Field Ψ) (_ : Algebra ArtinGaloisStruct462 Ψ) (W : Valuation Ψ ℝ≥0) (c : F →ₐ[ArtinGaloisStruct462] Ψ) (e : Ω →ₐ[ArtinGaloisStruct462] Ψ)
    (τ : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) (ρ : ℝ≥0), IsArtinGaloisExistsPred20 s W ∧ mvpolyPolyDerivDef_50 W e = w₀ ∧ WittSubspaceNs64 s W c e ∧ IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 W c) ∧
    (∀ y, τ (e y) = e y) ∧ G.pt ((τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c) = G.pt c + G.map e h ∧ ρ < 1 ∧ ∀ f, W (τ f - f) ≤ ρ * W f

def CoreArithmeticNs502 : Prop := ArtinGaloisStruct670 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (w₀ : Valuation Ω ℝ≥0)
  (u u' : F →ₐ[ArtinGaloisStruct462] Ω) (x : Valuation F ℝ≥0), IsArtinGaloisExistsPred20 s w₀ → mvpolyPolyDerivDef_50 w₀ u' = mvpolyPolyDerivDef_50 w₀ u → IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w₀ u) →
  IsArtinGaloisExistsPred214 s g x → (∀ f, w₀ (u f) ≤ 1 → w₀ (u' f - u f) < 1) → (G.ArtinGaloisStruct658 fun _ _ _ a b c => ∀ w, CoreArithmeticNs1794 s w →
    WittSubspaceNs64 s w a b → mvpolyPolyDerivDef_50 w a = mvpolyPolyDerivDef_50 w₀ u → mvpolyPolyDerivDef_50 w b = x → WittSubspaceNs64 s w c a ∧ IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w c)) →
      G.ArtinGaloisNs30 s g w₀ (G.pt u' - G.pt u)

def ArtinGaloisNs68 : Prop := ArtinGaloisStruct670 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (w₀ : Valuation Ω ℝ≥0)
  (a a' : F →ₐ[ArtinGaloisStruct462] Ω) (ν : F →ₐ[ArtinGaloisStruct462] F) (m : ℕ) (η : Valuation F ℝ≥0), 0 < m →
  G.pt ν = s.p ^ m • G.pt (AlgHom.id ArtinGaloisStruct462 F) → mvpolyPolyDerivDef_50 η ν = η → IsArtinGaloisExistsPred214 s g η → mvpolyPolyDerivDef_50 w₀ a = η → mvpolyPolyDerivDef_50 w₀ a' = η →
    G.ArtinGaloisNs30 s g w₀ (G.pt a' - G.pt a) → ∀ f, ¬IsArtinGaloisEqPred516 a w₀ ![a' f]

def IsArtinGaloisLePred : Prop := ArtinGaloisStruct670 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) (ν : F →ₐ[ArtinGaloisStruct462] F) (m : ℕ) η (t : ℝ≥0),
  G.IsMatrixLinearNeZeroPred2 φ x → artinGaloisDef_1520 s φ x < ⊤ → 0 < m → G.pt ν = s.p ^ m • G.pt (AlgHom.id ArtinGaloisStruct462 F) → mvpolyPolyDerivDef_50 η ν = η →
    IsArtinGaloisExistsPred332 s η (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t → artinGaloisDef_1520 s φ x ≤ t

def AbsStruct88 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
  (u : Valuation E ℝ≥0), {v : Valuation F ℝ≥0 | v.comap (algebraMap E F) = u}.Finite

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
