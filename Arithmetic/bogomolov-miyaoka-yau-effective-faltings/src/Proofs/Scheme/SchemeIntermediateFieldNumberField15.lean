import Proofs.Measure.MeasurableMeasureIntegral51

noncomputable section
namespace aux_sym_5167.AuxNs2369
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
namespace AuxNs409

section
variable {X T : Scheme.{0}} {L : Type} [Field L]

abbrev aux_sym_234 (p : Spec (.of L) ⟶ X) : X := p (IsLocalRing.closedPoint L)

def schemeDef_249 (t : Spec (.of L) ⟶ T) {V : T.Opens} (g : Γ(T, V)) (z : L) : Prop :=
  ∃ h : aux_sym_234 t ∈ V, Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z

variable [IsIntegral X]

def schemeDef_143 (X : Scheme.{0}) [IsIntegral X] : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)

def auxDef_11757 (U : X.Opens) (f : X.functionField) : Prop := ∀ z ∈ U, f ∈ aux_sym_5398 z

def auxDef_10329 (π : X ⟶ T) {V : T.Opens} (g : Γ(T, V)) (f : X.functionField) : Prop :=
  ∃ h : genericPoint X ∈ π ⁻¹ᵁ V, X.presheaf.germ _ _ h (π.app V g) = f

def AuxNs314 (p : Spec (.of L) ⟶ X) (b : Set L) (U : X.Opens) (S : Set X.functionField) : Prop :=
  aux_sym_234 p ∈ U ∧ ∀ f ∈ S, ∃ z ∈ b, algHomDef_4 p f z

end

def schemeDef_69 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X], (∀ f : X.functionField, IsOpen {z | f ∈ aux_sym_5398 z} ∧
  IsOpen {z | AuxNs5534 z f} ∧ ∀ z, f ∈ aux_sym_5398 z → (AuxNs5534 z f ↔ ¬ AuxNs4283 z f)) ∧
  (∀ y z : X, z ⤳ y → aux_sym_5398 y ≤ aux_sym_5398 z) ∧ ∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)), ∀ z ∈ U,
    X.presheaf.germ U _ h a ∈ aux_sym_5398 z ∧ (AuxNs5534 z (X.presheaf.germ U _ h a) ↔ z ∈ X.basicOpen a)

def AuxNs1781 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (p : Spec (.of L) ⟶ X),
  (∃ φ : aux_sym_5398 (aux_sym_234 p) →+* L, (∀ f z, algHomDef_4 p f z ↔ ∃ h, φ ⟨f, h⟩ = z) ∧ ∀ f, φ f ≠ 0 ↔ AuxNs5534 (aux_sym_234 p) f.1) ∧
  (∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)) z, aux_sym_234 p ∈ U →
    (algHomDef_4 p (X.presheaf.germ U _ h a) z ↔ schemeDef_249 p a z)) ∧ ∀ (L' : Type) [Field L'] (σ : L →+* L'),
      aux_sym_234 (spec σ ≫ p) = aux_sym_234 p ∧ ∀ f z', algHomDef_4 (spec σ ≫ p) f z' ↔ ∃ z, algHomDef_4 p f z ∧ σ z = z'

def auxDef_11446 : Prop := ∀ (T : Scheme.{0}) (V : T.Opens) (L : Type) [Field L], (∀ t : Spec (.of L) ⟶ T,
  (aux_sym_234 t ∈ V → ∃ φ : Γ(T, V) →+* L, ∀ g, (∀ z, schemeDef_249 t g z ↔ φ g = z) ∧ (φ g ≠ 0 ↔ aux_sym_234 t ∈ T.basicOpen g)) ∧
  (∀ (L' : Type) [Field L'] (σ : L →+* L') (g : Γ(T, V)) z, schemeDef_249 t g z → schemeDef_249 (spec σ ≫ t) g (σ z)) ∧
    ∀ (T' : Scheme.{0}) (π : T ⟶ T') (V' : T'.Opens) (h : V ≤ π ⁻¹ᵁ V') (g : Γ(T', V')) z, aux_sym_234 t ∈ V →
      (schemeDef_249 t (π.appLE V' V h g) z ↔ schemeDef_249 (t ≫ π) g z)) ∧
  (IsAffineOpen V → ∀ φ : Γ(T, V) →+* L, ∃! t : Spec (.of L) ⟶ T, ∀ g, schemeDef_249 t g (φ g))

def schemeRingHomEventuallyDef_2 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
  [∀ k, Field (L k)] (Ω : Type) [Field Ω] (ℓ : (∀ k, L k) →+* Ω) (p : ∀ k, Spec (.of (L k)) ⟶ X), ringHomEventuallyDef 𝒰 ℓ →
    ∃ q : Spec (.of Ω) ⟶ X, (∀ U : X.Opens, aux_sym_234 q ∈ U → ∀ᶠ k in 𝒰, aux_sym_234 (p k) ∈ U) ∧
      ∀ f z, algHomDef_4 q f z → ∃ w, ℓ w = z ∧ ∀ᶠ k in 𝒰, algHomDef_4 (p k) f (w k)

def AuxNs3918 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (L : Type) [Field L]
  (p : Spec (.of L) ⟶ X) (O : ValuationSubring L), (∀ n : ℕ, (n : L)⁻¹ ∈ O) →
    ∃ y, aux_sym_234 p ⤳ y ∧ ∀ f ∈ aux_sym_5398 y, ∃ z ∈ O, algHomDef_4 p f z

def schemeISupDef : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (ι : Type) [Finite ι]
  (U : ι → X.Opens) (S : ι → Set X.functionField), ⨆ i, U i = ⊤ → (∀ i, (S i).Finite ∧ ∀ f ∈ S i, auxDef_11757 (U i) f) →
    ∃ N, ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ X) (β : ℕ+ → Set L), aux_decl_937 β → ∃ i, AuxNs314 p (β N) (U i) (S i)

def AuxNs468 : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] (π : X ⟶ T) (b : T ⟶ Spec (.of ℚ)) [IsSeparated b]
  (U : X.Opens) (V : T.Opens) (f : X.functionField), IsAffineOpen U → IsAffineOpen V → genericPoint X ∈ U ⊓ π ⁻¹ᵁ V →
  auxDef_11757 (U ⊓ π ⁻¹ᵁ V) f → ∃ (n : ℕ) (a g' : Fin n → X.functionField) (g : Fin n → Γ(T, V)),
    (∀ j, auxDef_11757 U (a j) ∧ auxDef_10329 π (g j) (g' j)) ∧ f = ∑ j, a j * g' j

def schemeRingHomISupDef : Prop := ∀ (Φ : AuxStruct314) (ι κ : Type) [Finite ι] [Finite κ] (W : ι → Φ.X.Opens) (V : ι → Φ.T.Opens)
  (U : κ → Φ.X.Opens) (S : ι → Set Φ.X.functionField) (S' : ι → κ → Set Φ.X.functionField), ⨆ i, W i = ⊤ → ⨆ j,
    U j = ⊤ →
  (∀ i, W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧ (S i).Finite ∧ ∀ f ∈ S i, auxDef_11757 (W i) f) →
  (∀ i j, IsAffineOpen (U j) ∧ (S' i j).Finite ∧ ∀ f ∈ S' i j, auxDef_11757 (U j ⊓ Φ.π ⁻¹ᵁ V i) f) →
    ∃ N, ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ Φ.X) (β : ℕ+ → Set E), aux_decl_937 β → ∃ i, AuxNs314 p (β N) (W i)
      (S i) ∧
      ∀ (L : Type) [Field L] (σ : E →+* L) (q : Spec (.of L) ⟶ Φ.X) (β' : ℕ+ → Set L), aux_decl_937 β' →
        (∀ M, Set.MapsTo σ (β M) (β' M)) → q ≫ Φ.π = spec σ ≫ p ≫ Φ.π → ∃ j, AuxNs314 q (β' N) (U j) (S' i j)

def AuxNs206 : Prop := ∀ (Y X : Scheme.{0}) [IsIntegral Y] [IsIntegral X] (i : Y ⟶ X),
  aux_sym_234 (schemeDef_143 Y ≫ i) = i (genericPoint Y) ∧ ∀ z : Y, ∀ f ∈ aux_sym_5398 (i z), ∃ f', algHomDef_4 (schemeDef_143 Y ≫ i) f f' ∧
    f' ∈ aux_sym_5398 z ∧ (AuxNs5534 z f' ↔ AuxNs5534 (i z) f) ∧
      ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ Y) a, aux_sym_234 p = z → (algHomDef_4 (p ≫ i) f a ↔ algHomDef_4 p f' a)

def algHomDef_67 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F),
    schemeDef_143 C.X ≫ C.hom = spec (algebraMap F C.field) ∧
  (∀ a z, algebraMap F C.field a ∈ aux_sym_5398 z) ∧
    ∀ (x : C.AuxStruct13) f a, algHomDef_4 x.1 f a ↔ AuxNs4283 x.aux_decl_415 (f - algebraMap F _ a)

def subalgebraDef_8 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F) (U : C.X.Opens)
  (B : Subalgebra F C.field), IsAffineOpen U → (B : Set C.field) = aux_decl_58 U → SubalgebraStruct2 B

def numberFieldDef_46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (x : C.AuxStruct13) τ,
    auxDef_14182 x τ →
  Transcendental F τ ∧ τ ∈ aux_sym_5398 x.aux_decl_415 ∧ ∀ f ∈ aux_sym_5398 x.aux_decl_415, ∃ e ∈ aux_sym_5398 x.aux_decl_415,
    D F _ f = e • D F _ τ

def schemeDef_144 : Prop := ∀ (X T : Scheme.{0}) (π : X ⟶ T) [SmoothOfRelativeDimension 1 π]
    [GeometricallyConnected π],
  GeometricallyIntegral π

def numberFieldMvpolyFinrankDef_11 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : AuxNs2369 F) (C' : AuxNs2369 E) (p : C'.X ⟶ C.X) (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
  schemeAlgHomDef p → AuxNs3650 n z G → ∃ (z' : Fin 2 → C'.field) (G' : MvPolynomial (Fin 2) E),
    AuxNs3650 n z' G' ∧ numberFieldMvpolyCoeffDef G' = finrank F E * numberFieldMvpolyCoeffDef G

def AuxStruct286 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : AuxNs2369 E) (x : C.AuxStruct13) T (m N : ℕ) (h : ℝ) τ
  (s : InfinitePlace E → C.field) (α : InfinitePlace E → E) (s' : FinitePlace E → C.field) (α' : FinitePlace E → E)
  (A : InfinitePlace E → ℝ), 0 < m → 0 < N → AuxNs785 x T m h → auxDef_14182 x τ → (Set.range α').Finite →
  (∀ v, AuxNs6166 x T m τ (s v) (α v) ∧ 1 ≤ A v ∧
    ∀ σ, InfinitePlace.mk σ = v → integralRingHomComplexDef σ m (s v) τ ≤ ENNReal.ofReal (A v)) →
  (∀ v, AuxNs6166 x T m τ (s' v) (α' v) ∧ IsLogarithmic2 (((N : C.field) * s' v) • aux_decl_196 E m (D E _ τ)) v.1) →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) ≤
      h + m * ∑ v : InfinitePlace E, v.mult * Real.log (2 * A v) + finrank ℚ E * Real.log N

def numberFieldAlgHomFinsetDef_5 {E : Type} [Field E] [NumberField E] {C : AuxNs2369 E} (x : C.AuxStruct13) {n n' : ℕ} (a : Fin n → E)
    (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E) (Y : Set (C.field × E))
  (Z : Finset (C.field × C.field × E)), auxDef_14182 x τ ∧ l ≠ 0 ∧ Y.Finite ∧ (∀ y ∈ Y, AuxNs6166 x ∅ m τ y.1 y.2) ∧
    Z.card ≤ M ∧ (∀ z ∈ Z, auxDef_2399 τ M H z) ∧ ∀ β : ℕ+ → Set E, aux_decl_937 β → ∃ y ∈ Y,
      (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧ ∀ β' : ℕ+ → Set C.field, aux_decl_937 β' →
        (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) → ∃ z ∈ Z, AuxNs1035 (β' N) m y.1 z

def AuxNs3144 : Prop := ∀ (m k M : ℕ) (N : ℕ+) (δ : ℝ), 0 < m → 0 < δ → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : AuxNs2369 E) (x : C.AuxStruct13) (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ H →
  numberFieldAlgHomFinsetDef_5 x a b m k M N H → AuxNs785 x ∅ m h → m * (logHeight a - logHeight b) ≤ k * h + δ * H + c * finrank ℚ E

def AuxNs3658 {F : Type} [Field F] (C : AuxNs2369 F) (t : C.field) (c : C.X →
    C.field) : Prop := Transcendental F t ∧
  ∀ y, c y ≠ 0 ∧ ∀ s : C.field, s • D F _ t ∈ submoduleDef_49 F (aux_sym_5398 y : Set C.field) ↔ s / c y ∈ aux_sym_5398 y

def numberFieldDef_197 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) t c, AuxNs3658 C t c →
  0 < C.aux_sym_2928 → ∀ y, ∃ m > 0, ∃ s, (∀ z, s / c z ^ m ∈ aux_sym_5398 z) ∧ AuxNs5534 y (s / c y ^ m)

def numberFieldDef_37 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), ∃ t c, AuxNs3658 C t c ∧
  D (Base C.hom) C.field t ≠ 0 ∧
    ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart2 C.hom U (e • D (Base C.hom) C.field t) ∧ ∀ z ∈ U, AuxNs5534 z (e / c z)

end AuxNs409

namespace AuxStruct314
open AuxNs409
variable (Φ : AuxStruct314)

abbrev K : Type := Φ.X.functionField

def AuxNs215 (c f e : Φ.K) : Prop := D (Base Φ.π) Φ.K f = (e * c) • Φ.θ

def auxDef_118 (z : Φ.X) : Prop := ∃ f ∈ aux_sym_5398 z, ∃ e, Φ.AuxNs215 (Φ.c z) f e ∧ AuxNs5534 z e

def auxDef_13980 (τ : Φ.T) : Prop := ∀ z, Φ.π z = τ → Φ.auxDef_118 z

structure AuxStruct203 where
  U : Φ.X.Opens
  V : Φ.T.Opens
  le : U ≤ Φ.π ⁻¹ᵁ V
  mem : genericPoint Φ.X ∈ U
  affine : IsAffineOpen U
  fld_774 : IsAffineOpen V

def AuxStruct203.A {Φ : AuxStruct314} (P : Φ.AuxStruct203) : Type := Γ(Φ.T, P.V)

def AuxStruct203.B {Φ : AuxStruct314} (P : Φ.AuxStruct203) : Type := Γ(Φ.X, P.U)

instance (P : Φ.AuxStruct203) : CommRing P.A := inferInstanceAs (CommRing Γ(Φ.T, P.V))
instance (P : Φ.AuxStruct203) : CommRing P.B := inferInstanceAs (CommRing Γ(Φ.X, P.U))
instance (P : Φ.AuxStruct203) : Algebra P.A P.B := (Φ.π.appLE P.V P.U P.le).hom.toAlgebra

def AuxStruct203.ι {Φ : AuxStruct314} (P : Φ.AuxStruct203) : P.B →+* Φ.K := (Φ.X.presheaf.germ P.U _ P.mem).hom

structure AuxStruct121 extends Φ.AuxStruct203 where
  e : Φ.K
  δ : Derivation toAuxStruct203.A toAuxStruct203.B toAuxStruct203.B
  fld_2489 : IsDualising2 δ
  nodal : auxDef_4549 δ
  slope : ∀ a, Φ.AuxNs215 e (toAuxStruct203.ι a) (toAuxStruct203.ι (δ a))
  unit : ∀ z ∈ U, AuxNs5534 z (e / Φ.c z)

theorem aux_lem_7012 (y : Φ.X) : ∃ χ : Φ.AuxStruct121, y ∈ χ.U := by
  obtain ⟨U, e, mem, ⟨V, h, g, a, a', δ, d, n, s⟩, u⟩ := Φ.aux_sym_7565 y
  exact ⟨⟨⟨U, V, h, g, a, a'⟩, e, δ, d, n, fun a => (s a).trans (mul_smul _ _ _).symm, u⟩, mem⟩

structure AuxNs4935 extends Φ.AuxStruct121 where
  n : ℕ
  u : Fin n → toAuxStruct203.B
  γ : Fin n → Fin n → toAuxStruct203.B
  g : Set toAuxStruct203.A
  h : toAuxStruct203.A → Fin n → toAuxStruct203.B
  finite : g.Finite
  eq : ∀ l, u l = ∑ l', γ l l' * δ (u l')
  eq' : ∀ a ∈ g, algebraMap _ _ a = ∑ l, h a l * δ (u l)
  smooth : ∀ τ ∈ V, Φ.auxDef_13980 τ ↔ ∃ a ∈ g, τ ∈ Φ.T.basicOpen (U := V) a

def AuxNs4935.aux_sym_10183 {Φ : AuxStruct314} (P : Φ.AuxNs4935) : Set Φ.K :=
  P.ι '' (Set.range P.u ∪ Set.range (Function.uncurry P.γ) ∪ Set.image2 P.h P.g Set.univ)

structure aux_sym_2892 (E : Type) [Field E] : Type 1 where
  C : AuxNs2369 E
  t : Spec (.of E) ⟶ Φ.T
  i : C.X ⟶ Φ.X
  isPullback : IsPullback i C.hom Φ.π t

variable {Φ} {E : Type} [Field E] (φ : Φ.aux_sym_2892 E)

abbrev aux_sym_2892.q : Spec (.of φ.C.field) ⟶ Φ.X := schemeDef_143 φ.C.X ≫ φ.i

def aux_sym_2892.auxDef_155 (P : Φ.AuxStruct203) (t : P.A →+* E) (ρ : P.B →+* φ.C.field) : Prop :=
  aux_sym_234 φ.q ∈ P.U ∧ (∀ g, schemeDef_249 φ.t (V := P.V) g (t g)) ∧ ∀ a, algHomDef_4 φ.q (P.ι a) (ρ a)

def aux_sym_2892.AuxNs2025 (ϑ : Ω[φ.C.field⁄E]) : Prop := ϑ ≠ 0 ∧ ∀ f e f' e', Φ.AuxNs215 (Φ.c (aux_sym_234 φ.q)) f e → algHomDef_4 φ.q f f' →
  algHomDef_4 φ.q e e' → D E φ.C.field f' = e' • ϑ

end AuxStruct314

namespace AuxNs409
open AuxStruct314

def AuxNs1676 : Prop := ∀ (Φ : AuxStruct314) (y : Φ.X), Φ.c y ≠ 0 ∧ (∀ᶠ z in nhds y, AuxNs5534 z (Φ.c y / Φ.c z)) ∧
  (∀ z, z ⤳ y → AuxNs5534 z (Φ.c y / Φ.c z)) ∧ ∀ f ∈ aux_sym_5398 y, ∃ e ∈ aux_sym_5398 y, Φ.AuxNs215 (Φ.c y) f e

def auxDef_7615 : Prop := ∀ Φ : AuxStruct314, IsOpen {z | Φ.auxDef_118 z} ∧ IsOpen {τ | Φ.auxDef_13980 τ} ∧
  ∀ χ : Φ.AuxStruct121, ∀ z ∈ χ.U, Φ.auxDef_118 z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a)

def AuxStruct20 : Prop := ∀ Φ : AuxStruct314, ∃ (n : ℕ) (P : Fin n → Φ.AuxNs4935), ⨆ j, (P j).U = ⊤

def auxDef_6653 (P : ∀ {Φ : AuxStruct314} {E : Type} [Field E] [CharZero E], Φ.aux_sym_2892 E → Prop) : Prop :=
  ∀ (Φ : AuxStruct314) (E : Type) [Field E] [CharZero E] (φ : Φ.aux_sym_2892 E), P φ

def auxDef_473 : Prop := auxDef_6653 fun {Φ E} _ _ φ => ∀ P : Φ.AuxStruct203, (aux_sym_234 φ.q ∈ P.U → ∃ t ρ, φ.auxDef_155 P t ρ) ∧
  ∀ t ρ, φ.auxDef_155 P t ρ → AuxNs48 t ρ ∧ IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = aux_decl_58 (φ.i ⁻¹ᵁ P.U) ∧ ∀ (R : Type) [CommRing R] [Algebra E R]
      (ν : P.B →+* R), ν.comp (algebraMap _ _) = (algebraMap E R).comp t →
        ∃ μ : Algebra.adjoin E (Set.range ρ) →ₐ[E] R, ∀ a, μ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ = ν a

def auxDef_1160 : Prop := auxDef_6653 fun {Φ _} _ _ φ => (∀ z, Φ.auxDef_118 (φ.i z)) ∧ Φ.auxDef_13980 (aux_sym_234 φ.t)

def AuxNs637 : Prop := auxDef_6653 fun φ => ∃ ϑ, φ.AuxNs2025 ϑ

def auxDef_8931 : Prop := auxDef_6653 fun {Φ E} _ _ φ => ∀ ϑ, φ.AuxNs2025 ϑ → ∀ z : φ.C.X, ∃ κ ≠ 0,
  algHomDef_4 φ.q (Φ.c (φ.i z) / Φ.c (aux_sym_234 φ.q)) κ ∧ (∀ f ∈ aux_sym_5398 z, ∃ e ∈ aux_sym_5398 z, D E φ.C.field f = (e * κ) • ϑ) ∧
    ∃ f ∈ aux_sym_5398 z, ∃ e, AuxNs5534 z e ∧ D E φ.C.field f = (e * κ) • ϑ

def numberFieldDef_71 : Prop := ∀ (Φ : AuxStruct314) (E : Type) [Field E] [NumberField E] (φ : Φ.aux_sym_2892 E) (x : φ.C.AuxStruct13),
  ∃ (τ κ : φ.C.field) (l : E), auxDef_14182 x τ ∧ l ≠ 0 ∧ φ.AuxNs2025 (κ • D E _ τ) ∧ ∀ T (m : ℕ) (η : Φ.K) η' α,
    (∀ z ∉ T, η / Φ.c (φ.i z) ^ m ∈ aux_sym_5398 (φ.i z)) → algHomDef_4 φ.q (η / Φ.c (aux_sym_234 φ.q) ^ m) η' →
    algHomDef_4 (x.1 ≫ φ.i) (η / Φ.c (aux_sym_234 (x.1 ≫ φ.i)) ^ m) α → α ≠ 0 → AuxNs6166 x T m τ (η' * κ ^ m) (α * l ^ m)

def auxDef_3091 : Prop := ∀ (Φ : AuxStruct314) (V : Φ.T.Opens), (∀ τ ∈ V, Φ.auxDef_13980 τ) →
  SmoothOfRelativeDimension 1 (Φ.π ∣_ V)

def schemeDef_82 : Prop := ∀ (Φ : AuxStruct314) (E : Type) [Field E] (t : Spec (.of E) ⟶ Φ.T), Φ.auxDef_13980 (aux_sym_234 t) →
  ∃ φ : Φ.aux_sym_2892 E, φ.t = t

def ringHomAlgHomDef_6 : Prop := auxDef_6653 fun {Φ E} _ _ φ => ∀ (P : Φ.AuxStruct203) (L : Type) [Field L] [Algebra E L]
  (t : P.A →+* E) (ρ : P.B →+* L), (∀ g, schemeDef_249 φ.t (V := P.V) g (t g)) → AuxNs48 t ρ →
    Algebra.Transcendental E L → Nonempty (φ.C.field ≃ₐ[E] L)

def auxDef_13402 : Prop := ∀ (Φ : AuxStruct314) (P : Φ.AuxStruct203) (g : P.A), schemeDef_181 Φ.π →
  (∀ τ ∈ Φ.T.basicOpen (U := P.V) g, Φ.auxDef_13980 τ) → auxDef_12003 P.B g

def auxDef_7880 {X : Scheme.{0}} [IsIntegral X] (c : X → X.functionField) : Prop :=
  ∀ y, ∀ᶠ z in nhds y, AuxNs5534 z (c y / c z)

def schemeDef_217 (P : ∀ {X : Scheme.{0}} [IsIntegral X] {n n' : ℕ}, (X → X.functionField) →
    (Fin n → X.functionField) → (Fin n' → X.functionField) → ℕ → Prop) : Prop := ∀ (X : Scheme.{0}) [IsIntegral X]
  (n n' : ℕ) c (s : Fin n → X.functionField) (r : Fin n' → X.functionField) (k : ℕ), auxDef_7880 c →
    aux_decl_163 c s r k → P c s r k

def AuxNs5196 : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] [CompactSpace X] (π : X ⟶ T) (c : X → X.functionField)
  (O : X → X.Opens), auxDef_7880 c → auxDef_7456 π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (W : Fin ν → X.Opens)
    (V : Fin ν → T.Opens) (η : Fin ν → X.functionField), ⨆ i, W i = ⊤ ∧ ∀ i, (∃ y, W i ≤ O y) ∧ W i ≤ π ⁻¹ᵁ V i ∧
      IsAffineOpen (V i) ∧ (∀ z, π z ∈ V i → η i / c z ^ m ∈ aux_sym_5398 z) ∧ ∀ z ∈ W i, AuxNs5534 z (η i / c z ^ m)

def auxDef_12517 : Prop := schemeDef_217 fun {X} _ _ _ c s r k => ∀ y, ∃ (O : X.Opens) (j : _), y ∈ O ∧ r j ≠ 0 ∧
  ∀ z ∈ O, ∀ (m : ℕ) η i, AuxNs5534 z (η / c z ^ m) → s i ^ m / (r j ^ m * η ^ k) ∈ aux_sym_5398 z

def schemeDef_272 : Prop := schemeDef_217 fun {X} _ _ _ c s r k => ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ X) a b
  (m : ℕ), auxDef_197 p s a → auxDef_197 p r b → ∃ l ≠ 0, ∀ η G α G' i j, s i ^ m = G * r j ^ m * η ^ k → algHomDef_4 p G G' →
    algHomDef_4 p (η / c (aux_sym_234 p) ^ m) α → l * a i ^ m = G' * b j ^ m * α ^ k

def AuxNs6238 : Prop := ∀ (Φ : AuxStruct314) (P : Φ.AuxNs4935) (n m : ℕ) (N : ℕ+), schemeDef_181 Φ.π → ∃ (M c : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.aux_sym_2892 E) (τ κ : φ.C.field) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E), φ.AuxNs2025 (κ • D E _ τ) → AuxNs3650 n z G → ∃ Z : Finset (φ.C.field × φ.C.field × E),
      Z.card ≤ M ∧ (∀ z ∈ Z, auxDef_2399 τ M (c * (numberFieldMvpolyCoeffDef G + finrank ℚ E)) z) ∧ ∀ (β : ℕ+ → Set φ.C.field)
        (η : Φ.K) η',
        aux_decl_937 β → AuxNs314 φ.q (β N) P.U (insert (η / P.e ^ m) P.aux_sym_10183) →
          algHomDef_4 φ.q (η / Φ.c (aux_sym_234 φ.q) ^ m) η' → ∃ z ∈ Z, AuxNs1035 (β (N * N')) m (η' * κ ^ m) z

def numberFieldMvpolyFinrankDef_111 : Prop := ∀ (Φ : AuxStruct314) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n : ℕ),
  auxDef_7456 Φ.π Φ.c → schemeDef_181 Φ.π → aux_decl_163 Φ.c s r k → ∃ m > 0, ∃ (M c : ℕ) (N : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.aux_sym_2892 E) (x : φ.C.AuxStruct13) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E) a b, AuxNs3650 n z G → auxDef_197 (x.1 ≫ φ.i) s a → auxDef_197 (x.1 ≫ φ.i) r b →
      numberFieldAlgHomFinsetDef_5 x a b m k M N (c * (numberFieldMvpolyCoeffDef G + finrank ℚ E))

end AuxNs409
end aux_sym_5167.AuxNs2369
