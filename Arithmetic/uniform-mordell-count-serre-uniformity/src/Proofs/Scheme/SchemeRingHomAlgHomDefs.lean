import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace32

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 CategoryTheory AlgebraicGeometry

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

structure AuxNs6868 (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K) : Type 1 where
  X : Scheme.{0}
  t : X ⟶ Spec (.of R)
  a : Spec (.of (aux_sym_354 R φ)) ⟶ X
  b : Spec (.of (aux_sym_354 R φ⁻¹)) ⟶ X
  scheme_fld_17 : IsOpenImmersion a
  scheme_fld_15 : IsOpenImmersion b
  cover : Set.range a ∪ Set.range b = Set.univ
  aux_sym_4442 : a ≫ t = spec (algebraMap R _)
  alg_hom_fld_32 : b ≫ t = spec (algebraMap R _)
  meet : IsPullback (spec (Subalgebra.inclusion (le_sup_left (b := aux_sym_354 R φ⁻¹))).toRingHom)
    (spec (Subalgebra.inclusion (le_sup_right (a := aux_sym_354 R φ))).toRingHom) a b

def AuxNs4442 : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) [IsProper t]
  (W : ValuationSubring X.functionField), (∀ a, aux_sym_391 t a ∈ W) → ∃! x : X, AuxNs4911 W (aux_sym_5398 x)

def auxDef_208 : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) (U : X.Opens),
  genericPoint X ∈ U → (∀ a, aux_sym_391 t a ∈ aux_decl_58 U) ∧ (∀ f, f ∈ aux_decl_58 U ↔ ∀ x ∈ U, f ∈ aux_sym_5398 x) ∧
    (IsAffineOpen U → (∀ x ∈ U, ∀ f ∈ aux_sym_5398 x, ∃ s ∈ aux_decl_58 U, s ≠ 0 ∧ s⁻¹ ∈ aux_sym_5398 x ∧ s * f ∈ aux_decl_58 U) ∧
      ∀ W : ValuationSubring X.functionField, aux_decl_58 U ⊆ W → ∃ x ∈ U, AuxNs4911 W (aux_sym_5398 x))

def AuxNs4495 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K),
  (∀ a, e (aux_sym_391 t a) = algebraMap R K a) → ∀ x : X, ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
    IsAffineOpen U ∧ (B : Set K) = e '' aux_decl_58 U ∧ AuxStruct170 B z

def auxDef_8338 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (e : X.functionField ≃+* K),
  (∀ a, e (aux_sym_391 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K), aux_decl_856 𝒜

def auxDef_13539 (P : ∀ {F : Type} [Field F] (C : AuxNs2369 F) (O : ValuationSubring F) (𝒳 : Scheme.{0})
    (_ : 𝒳 ⟶ Spec (.of O)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t → IsPullback i C.hom t (spec O.subtype) → P C O 𝒳 t i

def AuxNs1403 : Prop := auxDef_13539 fun {F} _ C O 𝒳 t i => IsOpenImmersion i ∧ ∃ (_ : IsIntegral 𝒳)
  (e : 𝒳.functionField ≃+* C.field), ∀ a : O, e (aux_sym_391 t a) = algebraMap F C.field a

def auxDef_5210 : Prop := auxDef_13539 fun _ _ _ t _ => SmoothOfRelativeDimension 1 t

def AuxNs1134 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F), auxDef_145 F C.field ∧
  ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W}, ∀ x, (e x).1.toSubring = aux_sym_5398 x ∧
    ((e x).1 ≠ ⊤ → IsClosed {x} ∧ x ≠ genericPoint C.X)

def algHomDef_46 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F) (f : C.field), IsAlgebraic F f →
  ∃ c, algebraMap F C.field c = f

def aux_sym_309 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F),
  ∃ e : C.AuxStruct13 ≃ aux_sym_7738 F C.field, ∀ x, (e x).1.toSubring = aux_sym_5398 x.aux_decl_415

def subalgebraDef_16 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : AuxNs2369 F) (U V : C.X.Opens), C.AuxNs151 U V →
  ∃ A B : Subalgebra F C.field, AuxNs295 A B ∧ C.aux_sym_10183 U = A.toSubmodule ∧ C.aux_sym_10183 V = B.toSubmodule ∧
    C.aux_sym_10183 (U ⊓ V) = (A ⊔ B).toSubmodule

def AuxNs289 : Prop := ∀ (F : Type) [Field F] (C C' : AuxNs2369 F) (e : C'.field →ₐ[F] C.field), ∃ f : C.X ⟶ C'.X,
  f ≫ C'.hom = C.hom ∧ C.X.fromSpecStalk (genericPoint C.X) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

def auxDef_11 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 →
  (∀ f, f ∈ aux_sym_354 R φ ⊔ aux_sym_354 R φ⁻¹ ↔ ∃ n : ℕ, φ ^ n * f ∈ aux_sym_354 R φ) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_left (a := aux_sym_354 R φ) (b := aux_sym_354 R φ⁻¹))).toRingHom) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_right (a := aux_sym_354 R φ) (b := aux_sym_354 R φ⁻¹))).toRingHom)

def AuxNs1830 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 → Nonempty (AuxNs6868 R φ)

def auxDef_3575 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : AuxNs6868 R φ), IsSeparated G.t

def AuxNs1964 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : AuxNs6868 R φ), φ ≠ 0 →
  ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) →
    IsProper G.t) ∧ ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth R (aux_sym_354 R ψ)) → Smooth G.t)

def AuxNs1901 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)
  (G : AuxNs6868 O φ), φ ≠ 0 → ∃ (G' : AuxNs6868 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype)

def AuxNs6459 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : AuxNs6868 F φ),
  auxDef_3164 F K → Transcendental F φ → GeometricallyIntegral G.t

def AuxNs4855 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : AuxNs6868 F φ),
  auxDef_3164 F K → Transcendental F φ → ∃ (C : AuxNs2369 F) (e : C.X ≅ G.X), e.hom ≫ G.t = C.hom ∧
    Nonempty (C.field ≃ₐ[F] K) ∧ ∃ U V, C.AuxNs151 U V

def AuxNs3173 : Prop := ∀ (g r : ℕ) (ε B : ℝ), numberFieldLaurentFinrankDef_2 g r ε B ↔ numberFieldPlaceLaurentDef_14 g r ε B

def AuxNs471 : Prop := ∀ (F ι : Type) [Field F] [Finite ι] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)],
  ∃ (n : ℕ) (C : Fin n → AuxNs2369 F), n ≤ Nat.card ι ∧ ∀ (C' : AuxNs2369 F) (i : ι), Nonempty (C'.field ≃ₐ[F] K i) →
    ∃ j, C'.auxDef_247 (C j)

end aux_sym_5167.AuxNs2369
