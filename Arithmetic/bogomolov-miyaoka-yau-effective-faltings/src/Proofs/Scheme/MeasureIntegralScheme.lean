import Proofs.Scheme.SchemeIntermediateFieldNumberField30

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory AuxNs2369
open scoped ENNReal NNReal TensorProduct

def AuxStruct170 {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ IsDualising2 d ∧ auxDef_4549 d

section
variable {E : Type} [Field E] (C : AuxNs2369 E)

def aux_decl_105 {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure AuxNs6188 {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ AuxStruct170 f U δ

def auxDef_2470 {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, AuxStruct170 f U δ ∧ ∀ a, D E C.field (aux_decl_105 C i U h a) = aux_decl_105 C i U h (δ a) • ϑ

def aux_decl_355 {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  AuxNs6188 C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, auxDef_2470 C f i U h ϑ → ∃ a, ω = aux_decl_105 C i U h a • aux_decl_196 E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def aux_decl_440 (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    AuxNs2277 q.1 t T ∧ ∀ j, AuxNs2277 q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def matrixDetRingHomDef_11 (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, aux_decl_440 C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def auxDef_6 : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : auxDef_2470 C f i U h ϑ), .span (𝓞 E) (.range fun a => aux_decl_105 C i U h a • aux_decl_196 E m ϑ)

structure AuxNs564 {n : ℕ} (ξ : Fin n → auxDef_6 C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (auxDef_6 C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • aux_decl_196 E m (D E _ t)

end

def submoduleCardDef_3 (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def schemeNumberFieldRingHomDef_2 {E : Type} [Field E] [NumberField E] (C : AuxNs2369 E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → auxDef_6 C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (submoduleCardDef_3 (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (matrixDetRingHomDef_11 C a σ m s t).toReal

def auxDef_13539 (P : ∀ {E : Type} [Field E] [NumberField E] (C : AuxNs2369 E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : AuxNs2369 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), AuxNs6188 C f i → 0 < m →
    P C f i m

def submoduleDef_79 : Prop := auxDef_13539 fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, AuxStruct170 f U δ → U ≠ ⊥ → ∃ h, Function.Injective (aux_decl_105 C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (aux_decl_105 C i U h a) = aux_decl_105 C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ auxDef_6 C f i m ↔ ∀ U h ϑ, auxDef_2470 C f i U h ϑ → ∃ a, ω = aux_decl_105 C i U h a • aux_decl_196 E m ϑ) ∧
  (∀ ω, ω ∈ auxDef_6 C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ auxDef_2470 C f i U h ϑ ∧ ω = aux_decl_105 C i U h a • aux_decl_196 E m ϑ) ∧
  Module.Finite (𝓞 E) (auxDef_6 C f i m) ∧ Submodule.span E (auxDef_6 C f i m : Set _) = C.submoduleIInfDef_2 ∅ m

def finrankSubmoduleLogDef : Prop := auxDef_13539 fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → auxDef_6 C f i m) (s : Fin n → C.field), AuxNs564 C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → auxDef_6 C f i m) s t (a : ℝ≥0), AuxNs564 C f i m ξ s t → 0 < a →
    submoduleCardDef_3 (𝓞 E) ξ ≠ 0 ∧ submoduleCardDef_3 (𝓞 E) ξ = Nat.card (auxDef_6 C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < matrixDetRingHomDef_11 C a σ m s t ∧ matrixDetRingHomDef_11 C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < aux_decl_440 C a σ m s t c ∧ aux_decl_440 C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), aux_decl_440 C a σ m s t (fun j => σ (c j)) = a * C.aux_sym_127 σ m (∑ j, c j • s j) t) ∧
    ∀ (aux_sym_444 : Fin n → auxDef_6 C f i m) s' t', AuxNs564 C f i m aux_sym_444 s' t' →
      schemeNumberFieldRingHomDef_2 C 1 aux_sym_444 s' t' = schemeNumberFieldRingHomDef_2 C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev auxDef_13011 {A : Type} [CommRing A] (b : A) : Type := mvpolyIdealDef_22 (.X 0 * .X 1 - .C b)

def schemeMvpolyIdealDef {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (auxDef_13011 b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def auxDef_6610 (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ schemeMvpolyIdealDef f y (π ^ m)

def AuxNs269 [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ auxDef_6610 f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def auxDef_11711 : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : AuxNs2369 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), AuxNs6188 C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, auxDef_6610 f (f y).asIdeal y m) ∧
      ∀ m, auxDef_6610 f (f y).asIdeal y m → 0 < m ∧ (∀ m', auxDef_6610 f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → schemeMvpolyIdealDef f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, AuxNs269 f P.asIdeal)

section
variable {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev aux_sym_141 : Type := (l.valuation F).valuationSubring

def aux_sym_344 : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (aux_sym_141 l))) (i : C.X ⟶ 𝒳) (_ : AuxNs6188 C f i),
  ENat.card (AuxNs269 f (IsLocalRing.maximalIdeal _))

def aux_sym_7793 (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def aux_sym_358 : ℝ := sInf (insert (2 * C.aux_sym_2928 - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (aux_sym_141 l)))
  (i : C.X ⟶ 𝒳), AuxNs6188 C f i ∧ r = aux_sym_7793 C.aux_sym_2928 (∑ᶠ q : AuxNs269 f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def schemeLocalRingDef_3 (m : ℕ) : Prop := ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (aux_sym_141 l))) (i : C.X ⟶ 𝒳),
  aux_decl_355 C f i ∧ ∀ q : AuxNs269 f (IsLocalRing.maximalIdeal _), m ≤ q.1.2

def schemeIdealLogDef {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : AuxNs269 f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end aux_sym_5167.AuxNs6225.aux_sym_956
