import Proofs.SchemesCurves.SmoothCurveJacobianWith

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def IsChart {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ IsDualising d ∧ IsNodal d

section
variable {E : Type} [Field E] (C : SmoothCurve E)

def core_arithmetic_prop_of_inj_lem {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure IsModel {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ IsChart f U δ

def IsDerivMvpolyPolyNeZeroPred {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, IsChart f U δ ∧ ∀ a, D E C.field (core_arithmetic_prop_of_inj_lem C i U h a) = core_arithmetic_prop_of_inj_lem C i U h (δ a) • ϑ

def IsStable {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  IsModel C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, IsDerivMvpolyPolyNeZeroPred C f i U h ϑ → ∃ a, ω = core_arithmetic_prop_of_inj_lem C i U h a • power_2 E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def witt_subspace_eq_lem_48 (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    HasValue q.1 t T ∧ ∀ j, HasValue q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def submoduleMatrixDetDef_2 (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, witt_subspace_eq_lem_48 C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def CardStruct : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : IsDerivMvpolyPolyNeZeroPred C f i U h ϑ), .span (𝓞 E) (.range fun a => core_arithmetic_prop_of_inj_lem C i U h a • power_2 E m ϑ)

structure IsFrame {n : ℕ} (ξ : Fin n → CardStruct C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (CardStruct C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • power_2 E m (D E _ t)

end

def wedgeIndex (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def schemeDef_254 {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → CardStruct C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (submoduleMatrixDetDef_2 C a σ m s t).toReal

def IsPolynomialRingsPropPred62 (P : ∀ {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), IsModel C f i → 0 < m →
    P C f i m

def SectionIdentities : Prop := IsPolynomialRingsPropPred62 fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (core_arithmetic_prop_of_inj_lem C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (core_arithmetic_prop_of_inj_lem C i U h a) = core_arithmetic_prop_of_inj_lem C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ CardStruct C f i m ↔ ∀ U h ϑ, IsDerivMvpolyPolyNeZeroPred C f i U h ϑ → ∃ a, ω = core_arithmetic_prop_of_inj_lem C i U h a • power_2 E m ϑ) ∧
  (∀ ω, ω ∈ CardStruct C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ IsDerivMvpolyPolyNeZeroPred C f i U h ϑ ∧ ω = core_arithmetic_prop_of_inj_lem C i U h a • power_2 E m ϑ) ∧
  Module.Finite (𝓞 E) (CardStruct C f i m) ∧ Submodule.span E (CardStruct C f i m : Set _) = C.pluriforms ∅ m

def DegreeIdentities : Prop := IsPolynomialRingsPropPred62 fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → CardStruct C f i m) (s : Fin n → C.field), IsFrame C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → CardStruct C f i m) s t (a : ℝ≥0), IsFrame C f i m ξ s t → 0 < a →
    wedgeIndex (𝓞 E) ξ ≠ 0 ∧ wedgeIndex (𝓞 E) ξ = Nat.card (CardStruct C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < submoduleMatrixDetDef_2 C a σ m s t ∧ submoduleMatrixDetDef_2 C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < witt_subspace_eq_lem_48 C a σ m s t c ∧ witt_subspace_eq_lem_48 C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), witt_subspace_eq_lem_48 C a σ m s t (fun j => σ (c j)) = a * C.mass_2 σ m (∑ j, c j • s j) t) ∧
    ∀ (val_fld_48 : Fin n → CardStruct C f i m) s' t', IsFrame C f i m val_fld_48 s' t' →
      schemeDef_254 C 1 val_fld_48 s' t' = schemeDef_254 C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev NodeRing {A : Type} [CommRing A] (b : A) : Type := PlaneRing (.X 0 * .X 1 - .C b)

def IsNode {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (NodeRing b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def IsThick (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode f y (π ^ m)

def Node2 [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ IsThick f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def NodeIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
      ∀ m, IsThick f (f y).asIdeal y m → 0 < m ∧ (∀ m', IsThick f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → IsNode f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, Node2 f P.asIdeal)

section
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev Local2 : Type := (l.valuation F).valuationSubring

def nu_2 : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local2 l))) (i : C.X ⟶ 𝒳) (_ : IsModel C f i),
  ENat.card (Node2 f (IsLocalRing.maximalIdeal _))

def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def tau_2 : ℝ := sInf (insert (2 * C.genus - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local2 l)))
  (i : C.X ⟶ 𝒳), IsModel C f i ∧ r = rho C.genus (∑ᶠ q : Node2 f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def IsIdealSchemeExistsPred (m : ℕ) : Prop := ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local2 l))) (i : C.X ⟶ 𝒳),
  IsStable C f i ∧ ∀ q : Node2 f (IsLocalRing.maximalIdeal _), m ≤ q.1.2

def nodeSum {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : Node2 f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end Arithmetic2.Parshin.SchemeSetting
