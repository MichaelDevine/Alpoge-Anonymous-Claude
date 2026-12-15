import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisPred92
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Neron
open Arithmetic2.AbelianHeights.AbelianVariety (sectionValue)

abbrev Ground := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}

def IsSumExistsPred2 {R : Type} [CommRing R] {i : K →+* R} (P : A.points_2 i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure AbelianHeightsNs2 (A : AbelianVariety K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.points_2 e) i j k, IsSumExistsPred2 P (U i) → IsSumExistsPred2 P (U j) →
    sectionValue (toMul P).left _ (s j k) = sectionValue (toMul P).left _ (s j i) * sectionValue (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.points_2 e) j, IsSumExistsPred2 P (U j) → IsSumExistsPred2 Q (U j) →
    (∀ i, sectionValue (toMul P).left _ (s j i) = sectionValue (toMul Q).left _ (s j i)) → P = Q

abbrev WittSubspaceNs42 (A : AbelianVariety K) : Type := A.points_2 (RingHom.id K)

def module (S : Set (WittSubspaceNs42 A)) : AddSubgroup (WittSubspaceNs42 A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def CoreArithmeticNs18 (S : Set (WittSubspaceNs42 A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ IsSumExistsPred2 Q O

variable [NumberField K] (c : AbelianHeightsNs2 A m)

def AbelianHeightsNs2.height_2 (P : WittSubspaceNs42 A) : ℝ :=
  (⨆ j, Height.logHeight fun i => sectionValue (toMul P).left _ (c.s j i)) / finrank ℚ K

def AbelianHeightsNs2.abelianHeightsDef_12 (P : WittSubspaceNs42 A) : ℝ := limUnder atTop fun n : ℕ => c.height_2 (n • P) / n ^ 2

def AbelianHeightsNs2.matrixDef_8 (P : Fin r → WittSubspaceNs42 A) : ℝ :=
  (Matrix.of fun i j => (c.abelianHeightsDef_12 (P i + P j) - c.abelianHeightsDef_12 (P i) - c.abelianHeightsDef_12 (P j)) / 2).det

def Below (A : AbelianVariety K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, ω.Regular2 →
    (Eventually2 K A.SchemesCurvesStruct8 fun L' K' _ _ _ _ _ => IsSchemesCurvesPropPred32 ω (smoothMultipliers L' (𝓞 L') (ω.primeSpectrumCoeffDef L' K')) H) ∧
    ω.mvpolyPolyIdealDef_80 ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : SchemesCurvesNs618 A (𝓞 K), CoreArithmeticNs2408.IsArtinGaloisPropPred92 𝒩 ∨ IsProper 𝒩.hom →
      IsSchemesCurvesPropPred32 ω (𝒩.convexMeasureDef_76 (ω.primeSpectrumCoeffDef K A.SchemesCurvesStruct8)) H

def CoreArithmeticNs186 (T : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, AbelianHeightsNs2 A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : AbelianHeightsNs2 A m), T c (ack 32 (A.dim + finrank ℚ K))

def LangSilverman : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, CoreArithmeticNs18 {P} → Below A (B * c.abelianHeightsDef_12 P)

def IsAbsNeZeroPred34 : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, CoreArithmeticNs18 {P | c.abelianHeightsDef_12 P ≤ t} → Below A (B * t)

def HeightGap : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.abelianHeightsDef_12 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (WittSubspaceNs42 A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.abelianHeightsDef_12 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def IsLinIndepNeZeroPred : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → WittSubspaceNs42 A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.matrixDef_8 P ∧ (A.dim ≠ 0 → CoreArithmeticNs18 (Set.range P) → Below A ((B * r) ^ r * c.matrixDef_8 P))

def IsLogHeightFinrankNcardExistsPred : Prop := ∀ (K : Ground) [NumberField K] (g : ℕ) (H : ℝ), ∃ l : List (AbelianVariety K),
  ∀ A : AbelianVariety K, A.dim = g → Below A H → ∃ A' ∈ l, ∃ f : A.toOver ≅ A'.toOver, IsMonHom f.hom

def CMFieldProperties : Prop := (CoreArithmeticNs186 fun c _ => ∀ P, Tendsto (fun n : ℕ => c.height_2 (n • P) / n ^ 2) atTop (nhds (c.abelianHeightsDef_12 P)) ∧
    ∀ Q, c.abelianHeightsDef_12 (P + Q) + c.abelianHeightsDef_12 (P - Q) = 2 * c.abelianHeightsDef_12 P + 2 * c.abelianHeightsDef_12 Q) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∃ m, Nonempty (AbelianHeightsNs2 A m)) ∧
    ∃ ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, ω.Regular2

end CanonicalHeights
