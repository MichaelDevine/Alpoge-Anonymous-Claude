import Proofs.WittSubspace.SmoothCurveWittSubspaceExists

noncomputable section
namespace Arithmetic2.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
namespace AbelianHeightsStateNs

section
variable {X T : Scheme.{0}} {L : Type} [Field L]

abbrev sum_eq_lem_44 (p : Spec (.of L) ⟶ X) : X := p (IsLocalRing.closedPoint L)

def IsSchemeExistsPred16 (t : Spec (.of L) ⟶ T) {V : T.Opens} (g : Γ(T, V)) (z : L) : Prop :=
  ∃ h : sum_eq_lem_44 t ∈ V, Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z

variable [IsIntegral X]

def schemeDef_124 (X : Scheme.{0}) [IsIntegral X] : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)

def IsRegularOn (U : X.Opens) (f : X.functionField) : Prop := ∀ z ∈ U, f ∈ localRing z

def IsConvexMeasureMemPred8 (π : X ⟶ T) {V : T.Opens} (g : Γ(T, V)) (f : X.functionField) : Prop :=
  ∃ h : genericPoint X ∈ π ⁻¹ᵁ V, X.presheaf.germ _ _ h (π.app V g) = f

def MatrixLinearNs102 (p : Spec (.of L) ⟶ X) (b : Set L) (U : X.Opens) (S : Set X.functionField) : Prop :=
  sum_eq_lem_44 p ∈ U ∧ ∀ f ∈ S, ∃ z ∈ b, Value2 p f z

end

def IsAbsSchemeIffPred : Prop := ∀ (X : Scheme.{0}) [IsIntegral X], (∀ f : X.functionField, IsOpen {z | f ∈ localRing z} ∧
  IsOpen {z | IsUnitAt z f} ∧ ∀ z, f ∈ localRing z → (IsUnitAt z f ↔ ¬ VanishesAt z f)) ∧
  (∀ y z : X, z ⤳ y → localRing y ≤ localRing z) ∧ ∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)), ∀ z ∈ U,
    X.presheaf.germ U _ h a ∈ localRing z ∧ (IsUnitAt z (X.presheaf.germ U _ h a) ↔ z ∈ X.basicOpen a)

def SchemesCurvesNs258 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (p : Spec (.of L) ⟶ X),
  (∃ φ : localRing (sum_eq_lem_44 p) →+* L, (∀ f z, Value2 p f z ↔ ∃ h, φ ⟨f, h⟩ = z) ∧ ∀ f, φ f ≠ 0 ↔ IsUnitAt (sum_eq_lem_44 p) f.1) ∧
  (∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)) z, sum_eq_lem_44 p ∈ U →
    (Value2 p (X.presheaf.germ U _ h a) z ↔ IsSchemeExistsPred16 p a z)) ∧ ∀ (L' : Type) [Field L'] (σ : L →+* L'),
      sum_eq_lem_44 (spec σ ≫ p) = sum_eq_lem_44 p ∧ ∀ f z', Value2 (spec σ ≫ p) f z' ↔ ∃ z, Value2 p f z ∧ σ z = z'

def IsSchemeIffPred4 : Prop := ∀ (T : Scheme.{0}) (V : T.Opens) (L : Type) [Field L], (∀ t : Spec (.of L) ⟶ T,
  (sum_eq_lem_44 t ∈ V → ∃ φ : Γ(T, V) →+* L, ∀ g, (∀ z, IsSchemeExistsPred16 t g z ↔ φ g = z) ∧ (φ g ≠ 0 ↔ sum_eq_lem_44 t ∈ T.basicOpen g)) ∧
  (∀ (L' : Type) [Field L'] (σ : L →+* L') (g : Γ(T, V)) z, IsSchemeExistsPred16 t g z → IsSchemeExistsPred16 (spec σ ≫ t) g (σ z)) ∧
    ∀ (T' : Scheme.{0}) (π : T ⟶ T') (V' : T'.Opens) (h : V ≤ π ⁻¹ᵁ V') (g : Γ(T', V')) z, sum_eq_lem_44 t ∈ V →
      (IsSchemeExistsPred16 t (π.appLE V' V h g) z ↔ IsSchemeExistsPred16 (t ≫ π) g z)) ∧
  (IsAffineOpen V → ∀ φ : Γ(T, V) →+* L, ∃! t : Spec (.of L) ⟶ T, ∀ g, IsSchemeExistsPred16 t g (φ g))

def IsSchemeEventuallyPred : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
  [∀ k, Field (L k)] (Ω : Type) [Field Ω] (ℓ : (∀ k, L k) →+* Ω) (p : ∀ k, Spec (.of (L k)) ⟶ X), IsSurjIffPred 𝒰 ℓ →
    ∃ q : Spec (.of Ω) ⟶ X, (∀ U : X.Opens, sum_eq_lem_44 q ∈ U → ∀ᶠ k in 𝒰, sum_eq_lem_44 (p k) ∈ U) ∧
      ∀ f z, Value2 q f z → ∃ w, ℓ w = z ∧ ∀ᶠ k in 𝒰, Value2 (p k) f (w k)

def ArtinGaloisNs1770 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (L : Type) [Field L]
  (p : Spec (.of L) ⟶ X) (O : ValuationSubring L), (∀ n : ℕ, (n : L)⁻¹ ∈ O) →
    ∃ y, sum_eq_lem_44 p ⤳ y ∧ ∀ f ∈ localRing y, ∃ z ∈ O, Value2 p f z

def IsSchemeExistsPred18 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (ι : Type) [Finite ι]
  (U : ι → X.Opens) (S : ι → Set X.functionField), ⨆ i, U i = ⊤ → (∀ i, (S i).Finite ∧ ∀ f ∈ S i, IsRegularOn (U i) f) →
    ∃ N, ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ X) (β : ℕ+ → Set L), IsAbelianHeightsPropPred28 β → ∃ i, MatrixLinearNs102 p (β N) (U i) (S i)

def WittSubspaceNs80 : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] (π : X ⟶ T) (b : T ⟶ Spec (.of ℚ)) [IsSeparated b]
  (U : X.Opens) (V : T.Opens) (f : X.functionField), IsAffineOpen U → IsAffineOpen V → genericPoint X ∈ U ⊓ π ⁻¹ᵁ V →
  IsRegularOn (U ⊓ π ⁻¹ᵁ V) f → ∃ (n : ℕ) (a g' : Fin n → X.functionField) (g : Fin n → Γ(T, V)),
    (∀ j, IsRegularOn U (a j) ∧ IsConvexMeasureMemPred8 π (g j) (g' j)) ∧ f = ∑ j, a j * g' j

def IsSchemesCurvesExistsPred152 : Prop := ∀ (Φ : SchemesCurvesNs914) (ι κ : Type) [Finite ι] [Finite κ] (W : ι → Φ.X.Opens) (V : ι → Φ.T.Opens)
  (U : κ → Φ.X.Opens) (S : ι → Set Φ.X.functionField) (S' : ι → κ → Set Φ.X.functionField), ⨆ i, W i = ⊤ → ⨆ j,
    U j = ⊤ →
  (∀ i, W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧ (S i).Finite ∧ ∀ f ∈ S i, IsRegularOn (W i) f) →
  (∀ i j, IsAffineOpen (U j) ∧ (S' i j).Finite ∧ ∀ f ∈ S' i j, IsRegularOn (U j ⊓ Φ.π ⁻¹ᵁ V i) f) →
    ∃ N, ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ Φ.X) (β : ℕ+ → Set E), IsAbelianHeightsPropPred28 β → ∃ i, MatrixLinearNs102 p (β N) (W i)
      (S i) ∧
      ∀ (L : Type) [Field L] (σ : E →+* L) (q : Spec (.of L) ⟶ Φ.X) (β' : ℕ+ → Set L), IsAbelianHeightsPropPred28 β' →
        (∀ M, Set.MapsTo σ (β M) (β' M)) → q ≫ Φ.π = spec σ ≫ p ≫ Φ.π → ∃ j, MatrixLinearNs102 q (β' N) (U j) (S' i j)

def CoreArithmeticNs102 : Prop := ∀ (Y X : Scheme.{0}) [IsIntegral Y] [IsIntegral X] (i : Y ⟶ X),
  sum_eq_lem_44 (schemeDef_124 Y ≫ i) = i (genericPoint Y) ∧ ∀ z : Y, ∀ f ∈ localRing (i z), ∃ f', Value2 (schemeDef_124 Y ≫ i) f f' ∧
    f' ∈ localRing z ∧ (IsUnitAt z f' ↔ IsUnitAt (i z) f) ∧
      ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ Y) a, sum_eq_lem_44 p = z → (Value2 (p ≫ i) f a ↔ Value2 p f' a)

def SchemesCurvesStruct72 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F),
    schemeDef_124 C.X ≫ C.hom = spec (algebraMap F C.field) ∧
  (∀ a z, algebraMap F C.field a ∈ localRing z) ∧
    ∀ (x : C.CoreArithmeticNs62) f a, Value2 x.1 f a ↔ VanishesAt x.polynomial_rings_prop_lem_22 (f - algebraMap F _ a)

def SchemesCurvesStruct110 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F) (U : C.X.Opens)
  (B : Subalgebra F C.field), IsAffineOpen U → (B : Set C.field) = submoduleDef_2 U → ArtinGaloisStruct650 B

def SchemesCurvesStruct56 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) τ,
    IsAbelianHeightsEqPred1194 x τ →
  Transcendental F τ ∧ τ ∈ localRing x.polynomial_rings_prop_lem_22 ∧ ∀ f ∈ localRing x.polynomial_rings_prop_lem_22, ∃ e ∈ localRing x.polynomial_rings_prop_lem_22,
    D F _ f = e • D F _ τ

def IsSchemeEqPred10 : Prop := ∀ (X T : Scheme.{0}) (π : X ⟶ T) [SmoothOfRelativeDimension 1 π]
    [GeometricallyConnected π],
  GeometricallyIntegral π

def MvpolyPolyFinrankStruct2 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : SmoothCurve F) (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
  IsSchemesCurvesEqPred p → MatrixLinearNs1476 n z G → ∃ (z' : Fin 2 → C'.field) (G' : MvPolynomial (Fin 2) E),
    MatrixLinearNs1476 n z' G' ∧ logHeightSuppCoeffDef G' = finrank F E * logHeightSuppCoeffDef G

def CoreArithmeticNs3364 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E) (x : C.CoreArithmeticNs62) T (m N : ℕ) (h : ℝ) τ
  (s : InfinitePlace E → C.field) (α : InfinitePlace E → E) (s' : FinitePlace E → C.field) (α' : FinitePlace E → E)
  (A : InfinitePlace E → ℝ), 0 < m → 0 < N → SchemesCurvesNs96 x T m h → IsAbelianHeightsEqPred1194 x τ → (Set.range α').Finite →
  (∀ v, AbelianHeightsNs520 x T m τ (s v) (α v) ∧ 1 ≤ A v ∧
    ∀ σ, InfinitePlace.mk σ = v → IsNormSumIntegralEqPred σ m (s v) τ ≤ ENNReal.ofReal (A v)) →
  (∀ v, AbelianHeightsNs520 x T m τ (s' v) (α' v) ∧ IsLogarithmic (((N : C.field) * s' v) • power_2 E m (D E _ τ)) v.1) →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) ≤
      h + m * ∑ v : InfinitePlace E, v.mult * Real.log (2 * A v) + finrank ℚ E * Real.log N

def IsSchemesCurvesPropPred80 {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} (x : C.CoreArithmeticNs62) {n n' : ℕ} (a : Fin n → E)
    (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E) (Y : Set (C.field × E))
  (Z : Finset (C.field × C.field × E)), IsAbelianHeightsEqPred1194 x τ ∧ l ≠ 0 ∧ Y.Finite ∧ (∀ y ∈ Y, AbelianHeightsNs520 x ∅ m τ y.1 y.2) ∧
    Z.card ≤ M ∧ (∀ z ∈ Z, IsCardLePred18 τ M H z) ∧ ∀ β : ℕ+ → Set E, IsAbelianHeightsPropPred28 β → ∃ y ∈ Y,
      (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧ ∀ β' : ℕ+ → Set C.field, IsAbelianHeightsPropPred28 β' →
        (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) → ∃ z ∈ Z, MatrixLinearNs364 (β' N) m y.1 z

def WittSubspaceNs518 : Prop := ∀ (m k M : ℕ) (N : ℕ+) (δ : ℝ), 0 < m → 0 < δ → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (x : C.CoreArithmeticNs62) (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ H →
  IsSchemesCurvesPropPred80 x a b m k M N H → SchemesCurvesNs96 x ∅ m h → m * (logHeight a - logHeight b) ≤ k * h + δ * H + c * finrank ℚ E

def WittSubspaceNs614 {F : Type} [Field F] (C : SmoothCurve F) (t : C.field) (c : C.X →
    C.field) : Prop := Transcendental F t ∧
  ∀ y, c y ≠ 0 ∧ ∀ s : C.field, s • D F _ t ∈ formsOn F (localRing y : Set C.field) ↔ s / c y ∈ localRing y

def SchemesCurvesStruct250 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) t c, WittSubspaceNs614 C t c →
  0 < C.genus → ∀ y, ∃ m > 0, ∃ s, (∀ z, s / c z ^ m ∈ localRing z) ∧ IsUnitAt y (s / c y ^ m)

def SchemesCurvesStruct46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), ∃ t c, WittSubspaceNs614 C t c ∧
  D (Base C.hom) C.field t ≠ 0 ∧
    ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart C.hom U (e • D (Base C.hom) C.field t) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)

end AbelianHeightsStateNs

namespace SchemesCurvesNs914
open AbelianHeightsStateNs
variable (Φ : SchemesCurvesNs914)

abbrev K : Type := Φ.X.functionField

def WittSubspaceWeightsNs (c f e : Φ.K) : Prop := D (Base Φ.π) Φ.K f = (e * c) • Φ.θ

def IsSchemesCurvesExistsPred2 (z : Φ.X) : Prop := ∃ f ∈ localRing z, ∃ e, Φ.WittSubspaceWeightsNs (Φ.c z) f e ∧ IsUnitAt z e

def IsSchemesCurvesEqPred384 (τ : Φ.T) : Prop := ∀ z, Φ.π z = τ → Φ.IsSchemesCurvesExistsPred2 z

structure ArtinGaloisNs1844 where
  U : Φ.X.Opens
  V : Φ.T.Opens
  le : U ≤ Φ.π ⁻¹ᵁ V
  mem : genericPoint Φ.X ∈ U
  affine : IsAffineOpen U
  val_fld_1762 : IsAffineOpen V

def ArtinGaloisNs1844.A {Φ : SchemesCurvesNs914} (P : Φ.ArtinGaloisNs1844) : Type := Γ(Φ.T, P.V)

def ArtinGaloisNs1844.B {Φ : SchemesCurvesNs914} (P : Φ.ArtinGaloisNs1844) : Type := Γ(Φ.X, P.U)

instance (P : Φ.ArtinGaloisNs1844) : CommRing P.A := inferInstanceAs (CommRing Γ(Φ.T, P.V))
instance (P : Φ.ArtinGaloisNs1844) : CommRing P.B := inferInstanceAs (CommRing Γ(Φ.X, P.U))
instance (P : Φ.ArtinGaloisNs1844) : Algebra P.A P.B := (Φ.π.appLE P.V P.U P.le).hom.toAlgebra

def ArtinGaloisNs1844.ι {Φ : SchemesCurvesNs914} (P : Φ.ArtinGaloisNs1844) : P.B →+* Φ.K := (Φ.X.presheaf.germ P.U _ P.mem).hom

structure ComplexAnalyticNs64 extends Φ.ArtinGaloisNs1844 where
  e : Φ.K
  δ : Derivation toArtinGaloisNs1844.A toArtinGaloisNs1844.B toArtinGaloisNs1844.B
  val_fld_5656 : IsDualising δ
  nodal : IsNodal δ
  slope : ∀ a, Φ.WittSubspaceWeightsNs e (toArtinGaloisNs1844.ι a) (toArtinGaloisNs1844.ι (δ a))
  unit : ∀ z ∈ U, IsUnitAt z (e / Φ.c z)

theorem convex_measure_exists_lem_112 (y : Φ.X) : ∃ χ : Φ.ComplexAnalyticNs64, y ∈ χ.U := by
  obtain ⟨U, e, mem, ⟨V, h, g, a, a', δ, d, n, s⟩, u⟩ := Φ.artin_galois_eq_lem_7100 y
  exact ⟨⟨⟨U, V, h, g, a, a'⟩, e, δ, d, n, fun a => (s a).trans (mul_smul _ _ _).symm, u⟩, mem⟩

structure ConvexMeasureNs1584 extends Φ.ComplexAnalyticNs64 where
  n : ℕ
  u : Fin n → toArtinGaloisNs1844.B
  γ : Fin n → Fin n → toArtinGaloisNs1844.B
  g : Set toArtinGaloisNs1844.A
  h : toArtinGaloisNs1844.A → Fin n → toArtinGaloisNs1844.B
  finite : g.Finite
  eq : ∀ l, u l = ∑ l', γ l l' * δ (u l')
  eq' : ∀ a ∈ g, algebraMap _ _ a = ∑ l, h a l * δ (u l)
  smooth : ∀ τ ∈ V, Φ.IsSchemesCurvesEqPred384 τ ↔ ∃ a ∈ g, τ ∈ Φ.T.basicOpen (U := V) a

def ConvexMeasureNs1584.wittSubspaceDef_970 {Φ : SchemesCurvesNs914} (P : Φ.ConvexMeasureNs1584) : Set Φ.K :=
  P.ι '' (Set.range P.u ∪ Set.range (Function.uncurry P.γ) ∪ Set.image2 P.h P.g Set.univ)

structure CoreArithmeticNs1128 (E : Type) [Field E] : Type 1 where
  C : SmoothCurve E
  t : Spec (.of E) ⟶ Φ.T
  i : C.X ⟶ Φ.X
  isPullback : IsPullback i C.hom Φ.π t

variable {Φ} {E : Type} [Field E] (φ : Φ.CoreArithmeticNs1128 E)

abbrev CoreArithmeticNs1128.q : Spec (.of φ.C.field) ⟶ Φ.X := schemeDef_124 φ.C.X ≫ φ.i

def CoreArithmeticNs1128.IsPolynomialRingsPropPred (P : Φ.ArtinGaloisNs1844) (t : P.A →+* E) (ρ : P.B →+* φ.C.field) : Prop :=
  sum_eq_lem_44 φ.q ∈ P.U ∧ (∀ g, IsSchemeExistsPred16 φ.t (V := P.V) g (t g)) ∧ ∀ a, Value2 φ.q (P.ι a) (ρ a)

def CoreArithmeticNs1128.IsForm (ϑ : Ω[φ.C.field⁄E]) : Prop := ϑ ≠ 0 ∧ ∀ f e f' e', Φ.WittSubspaceWeightsNs (Φ.c (sum_eq_lem_44 φ.q)) f e → Value2 φ.q f f' →
  Value2 φ.q e e' → D E φ.C.field f' = e' • ϑ

end SchemesCurvesNs914

namespace AbelianHeightsStateNs
open SchemesCurvesNs914

def CoreArithmeticNs910 : Prop := ∀ (Φ : SchemesCurvesNs914) (y : Φ.X), Φ.c y ≠ 0 ∧ (∀ᶠ z in nhds y, IsUnitAt z (Φ.c y / Φ.c z)) ∧
  (∀ z, z ⤳ y → IsUnitAt z (Φ.c y / Φ.c z)) ∧ ∀ f ∈ localRing y, ∃ e ∈ localRing y, Φ.WittSubspaceWeightsNs (Φ.c y) f e

def IsPolynomialRingsNeZeroPred34 : Prop := ∀ Φ : SchemesCurvesNs914, IsOpen {z | Φ.IsSchemesCurvesExistsPred2 z} ∧ IsOpen {τ | Φ.IsSchemesCurvesEqPred384 τ} ∧
  ∀ χ : Φ.ComplexAnalyticNs64, ∀ z ∈ χ.U, Φ.IsSchemesCurvesExistsPred2 z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a)

def MatrixLinearNs52 : Prop := ∀ Φ : SchemesCurvesNs914, ∃ (n : ℕ) (P : Fin n → Φ.ConvexMeasureNs1584), ⨆ j, (P j).U = ⊤

def IsSchemesCurvesEqPred202 (P : ∀ {Φ : SchemesCurvesNs914} {E : Type} [Field E] [CharZero E], Φ.CoreArithmeticNs1128 E → Prop) : Prop :=
  ∀ (Φ : SchemesCurvesNs914) (E : Type) [Field E] [CharZero E] (φ : Φ.CoreArithmeticNs1128 E), P φ

def IsSchemesCurvesExistsPred8 : Prop := IsSchemesCurvesEqPred202 fun {Φ E} _ _ φ => ∀ P : Φ.ArtinGaloisNs1844, (sum_eq_lem_44 φ.q ∈ P.U → ∃ t ρ, φ.IsPolynomialRingsPropPred P t ρ) ∧
  ∀ t ρ, φ.IsPolynomialRingsPropPred P t ρ → CoreArithmeticNs18 t ρ ∧ IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = submoduleDef_2 (φ.i ⁻¹ᵁ P.U) ∧ ∀ (R : Type) [CommRing R] [Algebra E R]
      (ν : P.B →+* R), ν.comp (algebraMap _ _) = (algebraMap E R).comp t →
        ∃ μ : Algebra.adjoin E (Set.range ρ) →ₐ[E] R, ∀ a, μ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ = ν a

def IsSchemesCurvesEqPred32 : Prop := IsSchemesCurvesEqPred202 fun {Φ _} _ _ φ => (∀ z, Φ.IsSchemesCurvesExistsPred2 (φ.i z)) ∧ Φ.IsSchemesCurvesEqPred384 (sum_eq_lem_44 φ.t)

def SchemesCurvesNs62 : Prop := IsSchemesCurvesEqPred202 fun φ => ∃ ϑ, φ.IsForm ϑ

def IsWittPropPred : Prop := IsSchemesCurvesEqPred202 fun {Φ E} _ _ φ => ∀ ϑ, φ.IsForm ϑ → ∀ z : φ.C.X, ∃ κ ≠ 0,
  Value2 φ.q (Φ.c (φ.i z) / Φ.c (sum_eq_lem_44 φ.q)) κ ∧ (∀ f ∈ localRing z, ∃ e ∈ localRing z, D E φ.C.field f = (e * κ) • ϑ) ∧
    ∃ f ∈ localRing z, ∃ e, IsUnitAt z e ∧ D E φ.C.field f = (e * κ) • ϑ

def IsSchemesCurvesExistsPred56 : Prop := ∀ (Φ : SchemesCurvesNs914) (E : Type) [Field E] [NumberField E] (φ : Φ.CoreArithmeticNs1128 E) (x : φ.C.CoreArithmeticNs62),
  ∃ (τ κ : φ.C.field) (l : E), IsAbelianHeightsEqPred1194 x τ ∧ l ≠ 0 ∧ φ.IsForm (κ • D E _ τ) ∧ ∀ T (m : ℕ) (η : Φ.K) η' α,
    (∀ z ∉ T, η / Φ.c (φ.i z) ^ m ∈ localRing (φ.i z)) → Value2 φ.q (η / Φ.c (sum_eq_lem_44 φ.q) ^ m) η' →
    Value2 (x.1 ≫ φ.i) (η / Φ.c (sum_eq_lem_44 (x.1 ≫ φ.i)) ^ m) α → α ≠ 0 → AbelianHeightsNs520 x T m τ (η' * κ ^ m) (α * l ^ m)

def IsSchemesCurvesMemPred6 : Prop := ∀ (Φ : SchemesCurvesNs914) (V : Φ.T.Opens), (∀ τ ∈ V, Φ.IsSchemesCurvesEqPred384 τ) →
  SmoothOfRelativeDimension 1 (Φ.π ∣_ V)

def IsSchemesCurvesExistsPred60 : Prop := ∀ (Φ : SchemesCurvesNs914) (E : Type) [Field E] (t : Spec (.of E) ⟶ Φ.T), Φ.IsSchemesCurvesEqPred384 (sum_eq_lem_44 t) →
  ∃ φ : Φ.CoreArithmeticNs1128 E, φ.t = t

def IsSchemesCurvesEqPred30 : Prop := IsSchemesCurvesEqPred202 fun {Φ E} _ _ φ => ∀ (P : Φ.ArtinGaloisNs1844) (L : Type) [Field L] [Algebra E L]
  (t : P.A →+* E) (ρ : P.B →+* L), (∀ g, IsSchemeExistsPred16 φ.t (V := P.V) g (t g)) → CoreArithmeticNs18 t ρ →
    Algebra.Transcendental E L → Nonempty (φ.C.field ≃ₐ[E] L)

def IsSchemesCurvesMemPred26 : Prop := ∀ (Φ : SchemesCurvesNs914) (P : Φ.ArtinGaloisNs1844) (g : P.A), InjAbsStruct Φ.π →
  (∀ τ ∈ Φ.T.basicOpen (U := P.V) g, Φ.IsSchemesCurvesEqPred384 τ) → IsRigid P.B g

def IsCoreArithmeticNeZeroPred26 {X : Scheme.{0}} [IsIntegral X] (c : X → X.functionField) : Prop :=
  ∀ y, ∀ᶠ z in nhds y, IsUnitAt z (c y / c z)

def IsSchemePropPred22 (P : ∀ {X : Scheme.{0}} [IsIntegral X] {n n' : ℕ}, (X → X.functionField) →
    (Fin n → X.functionField) → (Fin n' → X.functionField) → ℕ → Prop) : Prop := ∀ (X : Scheme.{0}) [IsIntegral X]
  (n n' : ℕ) c (s : Fin n → X.functionField) (r : Fin n' → X.functionField) (k : ℕ), IsCoreArithmeticNeZeroPred26 c →
    IsPresentation c s r k → P c s r k

def ArtinGaloisNs2364 : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] [CompactSpace X] (π : X ⟶ T) (c : X → X.functionField)
  (O : X → X.Opens), IsCoreArithmeticNeZeroPred26 c → IsSchemesCurvesExistsPred96 π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (W : Fin ν → X.Opens)
    (V : Fin ν → T.Opens) (η : Fin ν → X.functionField), ⨆ i, W i = ⊤ ∧ ∀ i, (∃ y, W i ≤ O y) ∧ W i ≤ π ⁻¹ᵁ V i ∧
      IsAffineOpen (V i) ∧ (∀ z, π z ∈ V i → η i / c z ^ m ∈ localRing z) ∧ ∀ z ∈ W i, IsUnitAt z (η i / c z ^ m)

def IsSchemesCurvesExistsPred138 : Prop := IsSchemePropPred22 fun {X} _ _ _ c s r k => ∀ y, ∃ (O : X.Opens) (j : _), y ∈ O ∧ r j ≠ 0 ∧
  ∀ z ∈ O, ∀ (m : ℕ) η i, IsUnitAt z (η / c z ^ m) → s i ^ m / (r j ^ m * η ^ k) ∈ localRing z

def IsSchemesCurvesExistsPred148 : Prop := IsSchemePropPred22 fun {X} _ _ _ c s r k => ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ X) a b
  (m : ℕ), IsImage p s a → IsImage p r b → ∃ l ≠ 0, ∀ η G α G' i j, s i ^ m = G * r j ^ m * η ^ k → Value2 p G G' →
    Value2 p (η / c (sum_eq_lem_44 p) ^ m) α → l * a i ^ m = G' * b j ^ m * α ^ k

def SchemesCurvesNs890 : Prop := ∀ (Φ : SchemesCurvesNs914) (P : Φ.ConvexMeasureNs1584) (n m : ℕ) (N : ℕ+), InjAbsStruct Φ.π → ∃ (M c : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.CoreArithmeticNs1128 E) (τ κ : φ.C.field) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E), φ.IsForm (κ • D E _ τ) → MatrixLinearNs1476 n z G → ∃ Z : Finset (φ.C.field × φ.C.field × E),
      Z.card ≤ M ∧ (∀ z ∈ Z, IsCardLePred18 τ M (c * (logHeightSuppCoeffDef G + finrank ℚ E)) z) ∧ ∀ (β : ℕ+ → Set φ.C.field)
        (η : Φ.K) η',
        IsAbelianHeightsPropPred28 β → MatrixLinearNs102 φ.q (β N) P.U (insert (η / P.e ^ m) P.wittSubspaceDef_970) →
          Value2 φ.q (η / Φ.c (sum_eq_lem_44 φ.q) ^ m) η' → ∃ z ∈ Z, MatrixLinearNs364 (β (N * N')) m (η' * κ ^ m) z

def IsMvpolyPolyFinrankExistsPred112 : Prop := ∀ (Φ : SchemesCurvesNs914) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n : ℕ),
  IsSchemesCurvesExistsPred96 Φ.π Φ.c → InjAbsStruct Φ.π → IsPresentation Φ.c s r k → ∃ m > 0, ∃ (M c : ℕ) (N : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.CoreArithmeticNs1128 E) (x : φ.C.CoreArithmeticNs62) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E) a b, MatrixLinearNs1476 n z G → IsImage (x.1 ≫ φ.i) s a → IsImage (x.1 ≫ φ.i) r b →
      IsSchemesCurvesPropPred80 x a b m k M N (c * (logHeightSuppCoeffDef G + finrank ℚ E))

end AbelianHeightsStateNs
end Arithmetic2.SmoothCurve
