import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct322

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter Height KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

theorem core_arithmetic_eq_lem_13762 : CoreArithmeticStruct526 := SchemesCurvesNs12.core_arithmetic_eq_lem_13762 AbelianHeightsStateNs.core_arithmetic_prop_lem_2590 SmoothCurve.core_arithmetic_eq_lem_1570

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n₁ n₂ n₃ n₄ : ℕ}

abbrev WittSubspaceNs42 (U : ValuationSubring L) : Prop := ∀ q : ℚ, (q : L) ∈ U

def Le (b : Set L) (k k' : ℕ) (l : L) (A : Fin n₁ → L) (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) : Prop :=
  ∃ j i', ∀ i j', ∃ G ∈ b, l * (A i ^ k' * B' j' ^ k) = G * (B j ^ k' * A' i' ^ k)

def ConvexMeasureNs764 (U : ValuationSubring L) (k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) (γ : L) : Prop := γ ≠ 0 ∧ ∃ i j,
  (∀ i', U.valuation (A i') ≤ U.valuation (A i)) ∧ (∀ j', U.valuation (B j') ≤ U.valuation (B j)) ∧
    U.valuation (A i) = U.valuation γ ^ k * U.valuation (B j)

def IsPrimeExistsPred196 (O : ValuationSubring L) (A : Fin n₁ → L) (a : Fin n₁ → K) : Prop :=
  a ≠ 0 ∧ ∃ μ, ∀ i, O.valuation (μ * A i - algebraMap K L (a i)) < 1

def MatrixLinearExpansionNs {X : Scheme.{0}} [IsIntegral X] (q : Spec (.of L) ⟶ X) (U : ValuationSubring L) (y : X) : Prop :=
  sum_eq_lem_44 q ⤳ y ∧ ∀ f ∈ localRing y, ∃ z ∈ U, Value2 q f z

structure SchemesCurvesNs40 (Φ : CoreArithmeticStruct470) (d : Derivation K L L) : Type where
  q : Spec (.of L) ⟶ Φ.X
  p : Spec (.of K) ⟶ Φ.X
  A : Fin Φ.ν → L
  B : Fin Φ.ν' → L
  base : q ≫ Φ.π = spec (algebraMap K L) ≫ p ≫ Φ.π
  smooth : Φ.IsSchemesCurvesExistsPred2 (sum_eq_lem_44 q)
  off : sum_eq_lem_44 q ∉ Set.range Φ.z
  val_fld_2588 : A ≠ 0
  val_fld_1772 : B ≠ 0
  cross : ∀ (u f g : Φ.K) f' a b i j, D (Base Φ.π) Φ.K f = g • Φ.θ → Value2 q f f' → Value2 q (u * Φ.s i) a →
    Value2 q (u * g ^ Φ.k * Φ.r j) b → A i * b = d f' ^ Φ.k * a * B j

variable {Φ Φ' : CoreArithmeticStruct470} {d : Derivation K L L} (S : SchemesCurvesNs40 Φ d)

abbrev SchemesCurvesNs40.PolynomialRingsNs10 (U : ValuationSubring L) (γ : L) : Prop := ConvexMeasureNs764 U Φ.k S.A S.B γ

abbrev SchemesCurvesNs40.Le (S' : SchemesCurvesNs40 Φ' d) (b : Set L) : Prop := SchemesCurvesNs522.Le b Φ.k Φ'.k 1 S.A S.B S'.A S'.B

def SchemesCurvesNs40.IsIdealPrimeSchemeEqPred (γ : Φ.X → L) : Prop := ∀ y, sum_eq_lem_44 S.q ⤳ y → γ y ≠ 0 ∧
  (∀ z, sum_eq_lem_44 S.q ⤳ z → Value2 S.q (Φ.log_eq_lem_2 y / Φ.log_eq_lem_2 z) (γ y / γ z)) ∧ (∀ f e f' e', Φ.WittSubspaceWeightsNs (Φ.log_eq_lem_2 y) f e →
    Value2 S.q f f' → Value2 S.q e e' → d f' ^ Φ.k = (e' * γ y) ^ Φ.k) ∧ ∃ T : Finset Φ.K, (∀ f ∈ T, f ∈ localRing y) ∧
      ∀ U, (∀ f ∈ T, ∃ z ∈ U, Value2 S.q f z) → S.PolynomialRingsNs10 U (γ y)

def IsMatrixLinearExistsPred68 (Φ : CoreArithmeticStruct470) (p : Spec (.of K) ⟶ Φ.X) (w : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (σ : E →+* K) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E), IsImage p Φ.s (σ ∘ a) ∧ IsImage p Φ.r (σ ∘ b) ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end

def IsSchemesCurvesPropPred2 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : CoreArithmeticStruct470} {d : Derivation K L L},
    SchemesCurvesNs40 Φ d → Prop) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Φ : CoreArithmeticStruct470)
  (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d), P S

def IsWittSubspacePropPred6 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), IsSurjIffPred 𝒰 e →
    IsSurjIffPred 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P 𝒰 e ℓ

def CoreArithmeticNs3446 : Prop := ∀ (L : Type) [Field L] (U : ValuationSubring L) (n₁ n₂ k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) γ,
  0 < k → B ≠ 0 → ConvexMeasureNs764 U k A B γ → (∀ γ', ConvexMeasureNs764 U k A B γ' → U.valuation γ = U.valuation γ') ∧
    ∀ (n₃ n₄ k' : ℕ) (A' : Fin n₃ → L) (B' : Fin n₄ → L) γ', 0 < k' → B' ≠ 0 → ConvexMeasureNs764 U k' A' B' γ' →
      (Le U k k' 1 A B A' B' ↔ U.valuation γ ≤ U.valuation γ')

def Heights : Prop := ∀ (k k' : ℕ) (N : ℕ+), 0 < k → 0 < k' → ∃ c : ℝ, ∀ (K E E' : Type) [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field E] [NumberField E] [Field E'] [NumberField E'] (σ : E →+* K) (σ' : E' →+* K)
  (n₁ n₂ n₃ n₄ : ℕ) (a : Fin n₁ → E) (b : Fin n₂ → E) (a' : Fin n₃ → E') (b' : Fin n₄ → E') (l : K), a ≠ 0 → b ≠ 0 →
  a' ≠ 0 → b' ≠ 0 → l ≠ 0 → (∀ β, IsAbelianHeightsPropPred28 β → Le (β N) k k' l (σ ∘ a) (σ ∘ b) (σ' ∘ a') (σ' ∘ b')) →
    (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (logHeight a' - logHeight b') / (k' * finrank ℚ E') + c

def IsSubmoduleExpLePred : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n₁ n₂ n₃ n₄ k k' : ℕ) (N : ℕ+) (A : Fin n₁ → L)
  (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) (a b a' b' : _ → K), ∀ O ∈ card_le_lem_860 K L, IsPrimeExistsPred196 O A a →
  IsPrimeExistsPred196 O B b → IsPrimeExistsPred196 O A' a' → IsPrimeExistsPred196 O B' b' → Le O k k' 1 A B A' B' → Le O k' k 1 A' B' A B →
  (∀ β, IsAbelianHeightsPropPred28 β → Le (β N) k k' 1 A B A' B') → ∃ l ≠ 0, ∀ β, IsAbelianHeightsPropPred28 β → Le (β N) k k' l a b a' b'

def IsSchemesCurvesExistsPred6 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (U : ValuationSubring L) (s : Finset L) (F : L), WittSubspaceWeightNs2 W U →
  (∀ x ∈ s, x ∈ U) → (∃ x ∈ s, Transcendental K x) → (∀ O, Over K O → (∀ x ∈ s, x ∈ O) → F ∈ O) →
  (∀ V : Comp2 L W, (∀ x ∈ s, x ∈ V.V) → ∀ x ∈ s, ConvexMeasureNs1152 K V.V x → F ∈ V.V) → F ∈ U

def CoreArithmeticNs2600 : Prop := IsSchemesCurvesPropPred2 fun {K L} _ _ _ {Φ _} S => ∀ W : ValuationSubring K, WittSubspaceNs42 W → ∃ τ : Φ.T,
  ∀ U : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ U) → ∃ y, MatrixLinearExpansionNs S.q U y ∧ Φ.π y ⤳ τ ∧ (WittSubspaceWeightNs2 W U → Φ.π y = τ)

def GeneralPosition : Prop := IsSchemesCurvesPropPred2 fun S => ∃ γ, S.IsIdealPrimeSchemeEqPred γ

def IsLogHeightDiscrFinrankExistsPred14 : Prop := IsSchemesCurvesPropPred2 fun {K L} _ _ _ {_ _} S => ∀ (W : ValuationSubring K) (U : ValuationSubring L), WittSubspaceNs42 W →
  WittSubspaceWeightNs2 W U → ∃ j > 0, ∃ η γ, S.PolynomialRingsNs10 U γ ∧ U.valuation η = U.valuation γ ^ j ∧ ∀ U' : ValuationSubring L,
    (∀ a ∈ W, algebraMap K L a ∈ U') → ∃ γ', S.PolynomialRingsNs10 U' γ' ∧ U'.valuation η ≤ U'.valuation γ' ^ j

def Log2 : Prop := IsSchemesCurvesPropPred2 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, WittSubspaceNs42 U →
  ∃ γ v, S.PolynomialRingsNs10 U γ ∧ U.valuation γ ≤ U.valuation (d v / v)

def IsMvpolyPolyFinrankExistsPred102 : Prop := IsSchemesCurvesPropPred2 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, WittSubspaceNs42 U → ∃ (s : Finset L) (γ : L),
  (∀ x ∈ s, x ∈ U) ∧ (∃ x ∈ s, d x ≠ 0) ∧ ∀ U' : ValuationSubring L, WittSubspaceNs42 U' → (∀ x ∈ s, x ∈ U') →
    S.PolynomialRingsNs10 U' γ ∧ ∀ x ∈ s, U'.valuation (d x) ≤ U'.valuation γ

def MatrixLinearNs1690 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (Φ Φ' : CoreArithmeticStruct470) (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d) (S' : SchemesCurvesNs40 Φ' d),
  (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ U : ValuationSubring L, WittSubspaceNs42 U → S.Le S' U

def IsSchemesCurvesEqPred358 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K), IsSurjIffPred 𝒰 e → (∀ k, IsAlgClosed (E k)) → IsAlgClosed K

def IsSchemesCurvesExistsPred128 : Prop := IsWittSubspacePropPred6 fun _ {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ d : ∀ k, Derivation (E k) (L k) (L k),
  ∃ δ : Derivation K Ω Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k)

def IsSchemesCurvesExistsPred88 : Prop := IsWittSubspacePropPred6 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (Φ : CoreArithmeticStruct470)
  (d : ∀ k, Derivation (E k) (L k) (L k)) (δ : Derivation K Ω Ω) (S : ∀ k, SchemesCurvesNs40 Φ (d k)),
  (∀ w, δ (ℓ w) = ℓ fun k => d k (w k)) → ∃ S' : SchemesCurvesNs40 Φ δ, IsSchemesCurvesPropPred44 𝒰 ℓ (fun k => (S k).q) S'.q ∧
    (∀ i, S'.A i = ℓ fun k => (S k).A i) ∧ ∀ j, S'.B j = ℓ fun k => (S k).B j

def ConvexMeasureNs62 : Prop := ∀ (Φ : CoreArithmeticStruct470) (y : Φ.X), Φ.IsSchemesCurvesExistsPred2 y → ∃ (O : Φ.X.Opens) (u : Φ.K) (N : ℕ), y ∈ O ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d), sum_eq_lem_44 S.q ∈ O →
    ∃ x, Value2 S.q u x ∧ d x ≠ 0 ∧ (adjoin K (mvpolyPolyCoeffDef S.q) = ⊤ → FiniteDimensional K⟮x⟯ L ∧ finrank K⟮x⟯ L ≤ N) ∧
      ∃ s : Finset L, mvpolyPolyCoeffDef S.q ⊆ adjoin K (s : Set L) ∧ ∀ z ∈ s, IsAlgebraic K⟮x⟯ z

def SchemesCurvesStruct6 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (δ : Derivation K Ω Ω) (x : Ω),
  δ x ≠ 0 → Transcendental K x ∧ ∀ s : Finset Ω, (∀ z ∈ s, IsAlgebraic K⟮x⟯ z) → ∃ (L : IntermediateField K Ω)
    (d : Derivation K L L), ArtinGaloisNs1868.V.CoreArithmeticNs2252 K L ∧ (s : Set Ω) ⊆ L ∧ ∀ z : L, δ z = δ x * d z

def PolynomialRingsNs70 : Prop := IsSchemesCurvesPropPred2 fun {K Ω} _ _ _ {Φ δ} S => ∀ (L : IntermediateField K Ω) (d : Derivation K L L) (μ : Ω),
  mvpolyPolyCoeffDef S.q ⊆ L → (∀ z : L, δ z = μ * d z) → ∃ (S' : SchemesCurvesNs40 Φ d) (ν : Ω), ν ≠ 0 ∧
    (∀ i, S.A i = μ ^ Φ.k * ν * S'.A i) ∧ ∀ j, S.B j = ν * S'.B j

def IsSchemesCurvesEventuallyPred : Prop := IsWittSubspacePropPred6 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => (∀ k, IsAlgClosed (E k)) → IsAlgClosed K →
  ∀ M : IntermediateField K Ω, ArtinGaloisNs1868.V.CoreArithmeticNs2252 K M → ∀ O : ValuationSubring M, Over K O → ∃ P : ∀ k, ValuationSubring (L k),
    (∀ k, Over (E k) (P k)) ∧ ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ P k) → z ∈ O

def Bounded2 : Prop := ∀ Φ Φ' : CoreArithmeticStruct470, ∃ N : ℕ+, ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L]
  [Algebra K L] (d : Derivation K L L) (S : SchemesCurvesNs40 Φ d) (S' : SchemesCurvesNs40 Φ' d), adjoin K (mvpolyPolyCoeffDef S.q) = ⊤ →
  adjoin K (mvpolyPolyCoeffDef S'.q) = ⊤ → (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ β, IsAbelianHeightsPropPred28 β → S.Le S' (β N)

def ConvexMeasureNs28 : Prop := ∀ (Φ : CoreArithmeticStruct470) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ) (C : SmoothCurve K) (p : C.X ⟶ P.C.X) (x : C.CoreArithmeticNs62),
  Φ.IsAbelianHeightsPropPred18 Φ.s Φ.r Φ.k m P w → IsSchemesCurvesEqPred p → p x.polynomial_rings_prop_lem_22 = P.x.polynomial_rings_prop_lem_22 → ∃ (t : _) (i : C.X ⟶ Φ.X),
    IsPullback i C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧ IsMatrixLinearExistsPred68 Φ (x.1 ≫ i) w

def IsValIffPred28 : Prop := ∀ (Φ : CoreArithmeticStruct470) (K : Type) [Field K] [CharZero K] (φ : Φ.CoreArithmeticNs1128 K) (x : φ.C.CoreArithmeticNs62)
  (d : Derivation K φ.C.field φ.C.field), d ≠ 0 → φ.i x.polynomial_rings_prop_lem_22 ∉ Set.range Φ.z → ∃ S : SchemesCurvesNs40 Φ d, S.q = φ.q ∧
    ∀ (z : φ.C.X) (O : ValuationSubring φ.C.field), O.toSubring = localRing z → ∃ κ, ∃ a ∈ O, S.PolynomialRingsNs10 O (κ / a) ∧
      (∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) ∧ (∃ f ∈ O, O.valuation (d f) = O.valuation κ) ∧
      (O.valuation a < 1 → O.valuation (d a) = O.valuation κ) ∧ (O.valuation a < 1 ↔ φ.i z ∈ Set.range Φ.z)

def IsSchemesCurvesEqPred2 : Prop := ∀ (Φ : CoreArithmeticStruct470) (K : Type) [Field K] [CharZero K] (φ : Φ.CoreArithmeticNs1128 K) (x : φ.C.CoreArithmeticNs62)
  (d : Derivation K φ.C.field φ.C.field) (S : SchemesCurvesNs40 Φ d) (O : ValuationSubring φ.C.field) a b, S.q = φ.q →
  O.toSubring = localRing x.polynomial_rings_prop_lem_22 → IsImage (x.1 ≫ φ.i) Φ.s a → IsImage (x.1 ≫ φ.i) Φ.r b →
    IsPrimeExistsPred196 O S.A a ∧ IsPrimeExistsPred196 O S.B b

def TensorLiouvilleTellNs : Prop := SmoothCurve.IsCoreArithmeticExistsPred12

structure SchemesCurvesStruct206 : Prop extends CoreArithmeticStruct424

structure SchemesCurvesStruct130 : Prop extends SchemesCurvesStruct206 where
  val_fld_3456 : SchemesCurvesNs522.CoreArithmeticNs3446

structure SchemesCurvesStruct290 : Prop extends SchemesCurvesStruct130 where
  val_fld_6072 : SchemesCurvesNs522.Heights

structure SchemesCurvesStruct276 : Prop extends SchemesCurvesStruct290 where
  val_fld_5696 : SchemesCurvesNs522.IsSubmoduleExpLePred

structure SchemesCurvesStruct90 : Prop extends SchemesCurvesStruct276 where
  val_fld_3486 : SchemesCurvesNs522.IsSchemesCurvesExistsPred6

structure SchemesCurvesStruct18 : Prop extends SchemesCurvesStruct90 where
  val_fld_4354 : SchemesCurvesNs522.CoreArithmeticNs2600

structure SchemesCurvesStruct34 : Prop extends SchemesCurvesStruct18 where
  val_fld_5252 : SchemesCurvesNs522.GeneralPosition

structure SchemesCurvesStruct10 : Prop extends SchemesCurvesStruct34 where
  val_fld_4242 : SchemesCurvesNs522.IsLogHeightDiscrFinrankExistsPred14

structure SchemesCurvesStruct144 : Prop extends SchemesCurvesStruct10 where
  core_arithmetic_prop_of_prime_coeff_lem : SchemesCurvesNs522.Log2

structure WittSubspaceStruct58 : Prop extends SchemesCurvesStruct144 where
  val_fld_1886 : SchemesCurvesNs522.IsMvpolyPolyFinrankExistsPred102

structure SchemesCurvesStruct52 : Prop extends WittSubspaceStruct58 where
  val_fld_4868 : SchemesCurvesNs522.MatrixLinearNs1690

structure SchemesCurvesStruct84 : Prop extends SchemesCurvesStruct52 where
  val_fld_3360 : SchemesCurvesNs522.IsSchemesCurvesEqPred358

structure SchemesCurvesStruct132 : Prop extends SchemesCurvesStruct84 where
  val_fld_1952 : SchemesCurvesNs522.IsSchemesCurvesExistsPred128

structure SchemesCurvesStruct76 : Prop extends SchemesCurvesStruct132 where
  val_fld_2072 : SchemesCurvesNs522.IsSchemesCurvesExistsPred88

structure SchemesCurvesStruct64 : Prop extends SchemesCurvesStruct76 where
  val_fld_3334 : SchemesCurvesNs522.ConvexMeasureNs62

structure SchemesCurvesStruct74 : Prop extends SchemesCurvesStruct64 where
  val_fld_106 : SchemesCurvesNs522.SchemesCurvesStruct6

structure SchemesCurvesStruct212 : Prop extends SchemesCurvesStruct74 where
  val_fld_4894 : SchemesCurvesNs522.PolynomialRingsNs70

structure WittSubspaceStruct76 : Prop extends SchemesCurvesStruct212 where
  val_fld_5522 : SchemesCurvesNs522.IsSchemesCurvesEventuallyPred

structure SchemesCurvesStruct100 : Prop extends WittSubspaceStruct76 where
  val_fld_1448 : SchemesCurvesNs522.Bounded2

structure SchemesCurvesStruct184 : Prop extends SchemesCurvesStruct100 where
  val_fld_4738 : SchemesCurvesNs522.ConvexMeasureNs28

structure SchemesCurvesStruct20 : Prop extends SchemesCurvesStruct184 where
  val_fld_6218 : SchemesCurvesNs522.IsValIffPred28

structure WittSubspaceStruct142 : Prop extends SchemesCurvesStruct20 where
  val_fld_4098 : SchemesCurvesNs522.IsSchemesCurvesEqPred2

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
