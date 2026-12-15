module
public import Proofs.ArtinGalois.CoreArithmeticNs2408MvpolyPolyDeriv
public import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisPred92

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Neron Dual Matrix
open scoped NNReal ENNReal

def IsArtinGaloisPropPred76 {K Ω : Type} [Field K] [Field Ω] {A : AbelianVariety K} {i : K →+* Ω} (P : A.points_2 i)
    (χ : A.SchemesCurvesStruct8 →+* Ω) : Prop := (Additive.toMul P).left =
  Spec.map (CommRingCat.ofHom χ) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)

def IsArtinGaloisExistsPred590 {K : Type} [Field K] (A : AbelianVariety K) (n : ℕ) (φ : A.SchemesCurvesStruct8 →ₐ[K] A.SchemesCurvesStruct8) : Prop :=
  ∃ P : A.points_2 (algebraMap K A.SchemesCurvesStruct8), IsArtinGaloisPropPred76 P (RingHom.id _) ∧ IsArtinGaloisPropPred76 (n • P) (φ : _ →+* _)

def IsArtinGaloisPropPred2 {K F : Type} [Field K] [Field F] [Algebra ArtinGaloisStruct462 F] (A : AbelianVariety K) (a : K →+* ArtinGaloisStruct462)
    (ψ : A.SchemesCurvesStruct8 →+* F) (g : ℕ) : Prop :=
  (∃ (Φ : Type) (_ : Field Φ) (_ : Algebra ArtinGaloisStruct462 Φ) (i₁ i₂ μ : F →ₐ[ArtinGaloisStruct462] Φ)
    (P Q : A.points_2 ((algebraMap ArtinGaloisStruct462 Φ).comp a)) (φ : Φ) (x : Fin (g + g) → Φ), IsArtinGaloisPropPred150 i₁ i₂ ∧ PolynomialRingsNs102 μ i₂ ∧
    IsArtinGaloisPropPred76 P ((i₁ : F →+* Φ).comp ψ) ∧ IsArtinGaloisPropPred76 Q ((i₂ : F →+* Φ).comp ψ) ∧
    IsArtinGaloisPropPred76 (P + Q) ((μ : F →+* Φ).comp ψ) ∧ IsNormExistsPred48 φ x) ∧
  ∃ (ι : F →ₐ[ArtinGaloisStruct462] F) (P : A.points_2 ((algebraMap ArtinGaloisStruct462 F).comp a)), IsArtinGaloisPropPred76 P ψ ∧
    IsArtinGaloisPropPred76 (-P) ((ι : F →+* F).comp ψ)

def PointBounds.IsArtinGaloisPropPred152 {K F : Type} [Field K] [Field F] [Algebra ArtinGaloisStruct462 F] (G : PointBounds F) (A : AbelianVariety K)
    (ψ : A.SchemesCurvesStruct8 →+* F) : Prop := ∀ (n : ℕ) φ (ν : F →ₐ[ArtinGaloisStruct462] F), IsArtinGaloisExistsPred590 A n φ → (∀ y, ν (ψ y) = ψ (φ y)) →
  G.pt ν = n • G.pt (AlgHom.id ArtinGaloisStruct462 F)

structure MatrixStruct72 [Algebra ArtinGaloisStruct462 ℂ] {K E F : Type} [Field K] [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F]
    {g M : ℕ} {A : AbelianVariety K} {a : K →+* ArtinGaloisStruct462} (u : (Fin g → ℂ) →+ A.points_2 ((algebraMap ArtinGaloisStruct462 ℂ).comp a))
    (τ : Matrix (Fin g) (Fin g) ℂ) (x : CoreArithmeticNs3768 g M → E) (ψ : A.SchemesCurvesStruct8 →+* F) (j : F →ₐ[ArtinGaloisStruct462] E) :
    Prop where
  closure : SchemesCurvesNs520 a ψ
  back : Nonempty (E →ₐ[ArtinGaloisStruct462] F)
  point : ∀ z ev, CombinatoricsGraphAnalyticNs τ x z ev → IsArtinGaloisPropPred76 (u z) (((ev.comp j : F →ₐ[ArtinGaloisStruct462] ℂ) : F →+* ℂ).comp ψ)

def CoreArithmeticStruct500 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (A : AbelianVariety K) (i : K →+* Ω),
  (∀ χ : A.SchemesCurvesStruct8 →+* Ω, χ.comp (algebraMap K _) = i → ∃! P : A.points_2 i, IsArtinGaloisPropPred76 P χ) ∧
  (∀ (P : A.points_2 i) χ, IsArtinGaloisPropPred76 P χ → χ.comp (algebraMap K _) = i ∧ ∀ χ', IsArtinGaloisPropPred76 P χ' → χ' = χ) ∧
  (∀ P : A.points_2 i, (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ χ, IsArtinGaloisPropPred76 P χ) ∧
  ∀ (Ω' : Type) [Field Ω'] (l : Ω →+* Ω') (i' : K →+* Ω') (h : l.comp i = i'), Function.Injective (A.schemesCurvesDef_530 l h) ∧
    ∀ (P : A.points_2 i) χ, IsArtinGaloisPropPred76 P χ → IsArtinGaloisPropPred76 (A.schemesCurvesDef_530 l h P) (l.comp χ)

def ContStruct4 : Prop := ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X]
  [T0Space X] [Nonempty X] (f : X → X), Continuous f → topologicalKrullDim X < ⊤ → (∀ x y, x ⤳ y → f x = f y → x = y) →
    ∃ (x : X) (m : ℕ), 0 < m ∧ f^[m] x = x ∧ ∀ y, y ⤳ x → y = x

def SchemesCurvesNs126 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (𝒩 : SchemesCurvesNs618 A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (z : 𝒩.left), (𝒩.hom z).asIdeal = w.asIdeal →
  (∀ y, y ⤳ z → 𝒩.hom y = 𝒩.hom z → y = z) → ∃ O : Subalgebra (𝓞 K) A.SchemesCurvesStruct8, 𝒩.localRing z = O ∧
    IsSmoothPlace K O ∧ ∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1

def SchemesCurvesNs750 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (𝒩 : SchemesCurvesNs618 A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → IsArtinGaloisPropPred92 𝒩 → ∃ (z : 𝒩.left) (O : Subalgebra (𝓞 K) A.SchemesCurvesStruct8)
    (m : ℕ) (φ : A.SchemesCurvesStruct8 →ₐ[K] A.SchemesCurvesStruct8), 0 < m ∧ 𝒩.localRing z = O ∧ IsSmoothPlace K O ∧
      (∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1) ∧ IsArtinGaloisExistsPred590 A (n ^ m) φ ∧ ∀ x, φ x ∈ O ↔ x ∈ O

def SchemesCurvesPointsNs4 : Prop := IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ArtinGaloisDefsNs6) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (v : Valuation F ℝ≥0), s.WittSubspaceWeightNs2 a w → IsChart w O T → LinearRecurrenceNs4 L T →
    (∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c) → (∀ x, x ∈ O ↔ v (ψ x) ≤ 1) → CoreArithmeticNs1794 s v ∧ IsFrame v (ψ ∘ T)

def IsArtinGaloisIffPred124 : Prop := IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ArtinGaloisDefsNs6) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (φ : K →ₐ[L] K), s.WittSubspaceWeightNs2 a w → IsChart w O T → LinearRecurrenceNs4 L T → (∀ x, φ x ∈ O ↔ x ∈ O) →
    ∃ (ν : F →ₐ[ArtinGaloisStruct462] F) (v : Valuation F ℝ≥0) (j : ℕ), (∀ y, ν (ψ y) = ψ (φ y)) ∧ 0 < j ∧ mvpolyPolyDerivDef_50 v (ν ^ j) = v ∧
      CoreArithmeticNs1794 s v ∧ IsFrame v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def ArtinGaloisNs76 : Prop := IsMatrixPropPred24 fun g M _ τ E _ _ x => ∀ (K : Type) [Field K] [NumberField K]
  (A : AbelianVariety K) (a : K →+* ArtinGaloisStruct462) (m : ℕ) u, CombinatoricsGraphNs134 A a τ m u → m ∣ M →
    ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F) (ψ : A.SchemesCurvesStruct8 →+* F) (j : F →ₐ[ArtinGaloisStruct462] E),
      MatrixStruct72 (g := g) u τ x ψ j

def MatrixLinearNs2714 : Prop := ∀ [Algebra ArtinGaloisStruct462 ℂ] (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SchemesCurvesNs270 τ →
  SchemesCurvesNs270 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ))

def IsArtinGaloisExistsPred116 : Prop := IsMatrixPropPred24 fun g _ _ _ E _ _ _ => 0 < g → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra ArtinGaloisStruct462 Φ)
  (i₁ i₂ : E →ₐ[ArtinGaloisStruct462] Φ) (φ : Φ) (x : Fin (g + g) → Φ), IsArtinGaloisPropPred150 i₁ i₂ ∧ IsNormExistsPred48 φ x

def IsArtinGaloisLtPred42 : Prop := IsMatrixPropPred24 fun g _ _ τ E _ _ x => ∀ (K F : Type) [Field K] [NumberField K] [Field F]
  [Algebra ArtinGaloisStruct462 F] (A : AbelianVariety K) (a : K →+* ArtinGaloisStruct462) u (ψ : A.SchemesCurvesStruct8 →+* F) (j : F →ₐ[ArtinGaloisStruct462] E), 0 < g →
    MatrixStruct72 (a := a) u τ x ψ j → IsArtinGaloisPropPred2 A a ψ g

def ArtinGaloisStruct508 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra ArtinGaloisStruct462 F] (A : AbelianVariety K) (a : K →+* ArtinGaloisStruct462)
  (ψ : A.SchemesCurvesStruct8 →+* F) (g : ℕ), SchemesCurvesNs520 a ψ → IsArtinGaloisPropPred2 A a ψ g → ∃ G : PointBounds F, G.IsArtinGaloisPropPred152 A ψ

def PolynomialRingsNs112 : Prop := ArtinGaloisStruct670 fun F _ _ G _ g => ∀ (φ : F) (x : Fin g → F) (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ]
  (i₁ i₂ : F →ₐ[ArtinGaloisStruct462] Φ) (φ' : Φ) (x' : Fin (g + g) → Φ), LinearRecurrenceNs φ x → IsArtinGaloisPropPred150 i₁ i₂ → IsNormExistsPred48 φ' x' →
    G.IsMatrixLinearNeZeroPred2 φ x

def IsArtinGaloisPropPred24 (P : ∀ (K : IntermediateField ℚ ArtinGaloisStruct462) [NumberField K] (A : AbelianVariety K),
    AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ ArtinGaloisStruct462) [NumberField K] (A : AbelianVariety K) m, m.Regular2 → P K A m

def MeasurableExpAbsStruct : Prop := IsArtinGaloisPropPred24 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F)
  (ψ : A.SchemesCurvesStruct8 →+* F) (G : PointBounds F), SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ ∧
    CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.IsMatrixLinearNeZeroPred2 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.IsArtinGaloisPropPred152 A ψ

def AbsStruct96 : Prop := ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F] (s : ArtinGaloisDefsNs6) (g : ℕ) (φ : F) (x : Fin g → F),
  (∀ v t, IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t → RegularOn ArtinGaloisStruct462 {y | v y ≤ 1} (sum_eq_lem_32 ArtinGaloisStruct462 φ x) → t ≤ 1) ∧
  (CombinatoricsGraphNs90 φ x → ∃ n : ℕ, 0 < n ∧ ∀ s' : ArtinGaloisDefsNs6, s'.v n * artinGaloisDef_1520 s' φ x ≤ 1)

def CoreArithmeticNs190 {K F : Type} [Field K] [Field F] [Algebra ArtinGaloisStruct462 F] {g : ℕ} (a : K →+* ArtinGaloisStruct462) (𝔞 : Set K) (φ : F)
    (x : Fin g → F) : Prop := ∀ c ∈ 𝔞, ∀ s : ArtinGaloisDefsNs6, s.v (a c) * artinGaloisDef_1520 s φ x ≤ 1

def IsCoeffExistsPred34 : Prop := IsArtinGaloisPropPred24 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra ArtinGaloisStruct462 F)
  (ψ : A.SchemesCurvesStruct8 →+* F), SchemesCurvesNs520 (algebraMap K ArtinGaloisStruct462) ψ ∧ CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ 𝒩 : SchemesCurvesNs618 A (𝓞 K), IsArtinGaloisPropPred92 𝒩 ∨ IsProper 𝒩.hom → CoreArithmeticNs190 (algebraMap K ArtinGaloisStruct462)
      (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) (ψ m.coeff) fun j => ψ (m.coord j)

def CoreArithmeticNs2468 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g),
  CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) → ∃ c ∈ smoothMultipliers L (𝓞 L) (m.primeSpectrumCoeffDef L K), c ≠ 0

def AbelianHeightsNs438 : Prop := IsArtinGaloisPropPred34 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g)
  (𝔞 : Submodule (𝓞 L) L) (H : ℝ), 𝔞 ≠ ⊥ → CoreArithmeticNs190 a 𝔞 (ψ m.coeff) (fun j => ψ (m.coord j)) → IsAbelianHeightsEqPred10 m H →
    IsSchemesCurvesPropPred32 m (𝔞 : Set L) H

def IsArtinGaloisExistsPred472 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g)
  (𝔞 : Set L) (H : ℝ), IsAbelianHeightsExistsPred228 m → (∃ c ∈ smoothMultipliers L (𝓞 L) (m.primeSpectrumCoeffDef L K), c ≠ 0) →
    smoothMultipliers L (𝓞 L) (m.primeSpectrumCoeffDef L K) ⊆ 𝔞 → IsSchemesCurvesPropPred32 m 𝔞 H → IsAbelianHeightsEqPred10 m H

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
