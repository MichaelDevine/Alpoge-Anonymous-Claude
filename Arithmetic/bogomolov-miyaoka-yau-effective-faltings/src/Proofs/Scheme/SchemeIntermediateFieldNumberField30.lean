import Proofs.Scheme.MeasureIntegralScheme2

noncomputable section
namespace aux_sym_5167.AuxNs2369
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def jacobianWith_2 {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def IsDualising2 (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith_2 P.relation p)

def auxDef_4549 (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section
variable {X T : Scheme.{0}} [IsIntegral X]

def AuxNs5534 (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ aux_sym_5398 y ∧ f⁻¹ ∈ aux_sym_5398 y

def algHomDef_4 {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

def AuxNs564 {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ aux_sym_5398 y) ∧ ∃ i, AuxNs5534 y (u * s i)

def auxDef_197 {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, algHomDef_4 p (u * s i) (a i)

def auxDef_7456 (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ y, ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField),
  π y ∈ V ∧ (∀ z, π z ∈ V → s / c z ^ m ∈ aux_sym_5398 z) ∧ AuxNs5534 y (s / c y ^ m)

def aux_decl_163 {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, AuxNs564 y s u ∧ AuxNs564 y r (u * c y ^ k)

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra

def IsNodalChart2 (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), IsDualising2 δ ∧ auxDef_4549 δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

structure AuxStruct314 : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [scheme_alg_hom_of_number_field_lem : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  aux_sym_7565 : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart2 π U (e • θ) ∧ ∀ z ∈ U, AuxNs5534 z (e / c z)

def schemeDef_181 {X T : Scheme.{0}} (π : X ⟶ T) : Prop := ∀ (K : Type) [Field K] (C : AuxNs2369 K),
  {t : Spec (.of K) ⟶ T | ∃ i : C.X ⟶ X, IsPullback i C.hom π t}.Finite

namespace AuxStruct314
attribute [instance] integral proper scheme_alg_hom_of_number_field_lem connected
variable (Φ : AuxStruct314) {n n' : ℕ} (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField) (k : ℕ)

def finrankDef_64 (g d : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : AuxNs2369 F) (x : C.AuxStruct13) (C' : AuxNs2369 E) (p : C'.X ⟶ C.X) (x' : C'.AuxStruct13) S
  (t : Spec (.of E) ⟶ Φ.T) (i : C'.X ⟶ Φ.X) a b, finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S → schemeAlgHomDef p →
  p x'.aux_decl_415 = x.aux_decl_415 → IsPullback i C'.hom Φ.π t → auxDef_197 (x'.1 ≫ i) s a → auxDef_197 (x'.1 ≫ i) r b →
    logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end AuxStruct314

def auxDef_1824 (g : ℕ) : Prop := ∀ (Φ : AuxStruct314) (n n' : ℕ) (s : Fin n → Φ.X.functionField)
  (r : Fin n' → Φ.X.functionField) (k : ℕ), auxDef_7456 Φ.π Φ.c → schemeDef_181 Φ.π → 0 < k →
    aux_decl_163 Φ.c s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.finrankDef_64 s r k g d ε B

def schemeLocalRingDef_2 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (n : ℕ) (p : Spec (.of L) ⟶ X)
  (s : Fin n → X.functionField), ((∃ a, auxDef_197 p s a) ↔ ∃ u, AuxNs564 (p (IsLocalRing.closedPoint L)) s u) ∧
    ∀ a a', auxDef_197 p s a → auxDef_197 p s a' → ∃ l : Lˣ, a' = l • a

def derivationAevalDef_2 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
  (∀ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∃ δ : Derivation A B B,
    ∀ p, δ (aeval P.val p) = aeval P.val (jacobianWith_2 P.relation p)) ∧
  ∀ δ δ' : Derivation A B B, IsDualising2 δ → IsDualising2 δ' → ∃ a : B, δ' = a • δ

abbrev mvpolyIdealDef_22 {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

def auxDef_11711 : Prop := (∀ (A : Type) [CommRing A] (a : A) (f : MvPolynomial (Fin 2) A), f = .X 0 * .X 1 - C a →
  ∃ δ : Derivation A (mvpolyIdealDef_22 f) (mvpolyIdealDef_22 f), IsDualising2 δ ∧ auxDef_4549 δ ∧
    (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a)) ∧ ∀ f : MvPolynomial (Fin 2) ℚ, f = .X 0 ^ 2 - .X 1 ^ 3 →
      ∃ δ : Derivation ℚ (mvpolyIdealDef_22 f) (mvpolyIdealDef_22 f), IsDualising2 δ ∧ ¬ auxDef_4549 δ

def schemeNumberFieldDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F), 0 < C.aux_sym_2928 →
  ∃ (Φ : AuxStruct314) (t : Spec (.of F) ⟶ Φ.T) (i : C.X ⟶ Φ.X) (n : ℕ) (s : Fin n → Φ.X.functionField) (k : ℕ),
    auxDef_7456 Φ.π Φ.c ∧ schemeDef_181 Φ.π ∧ IsPullback i C.hom Φ.π t ∧ 0 < k ∧ aux_decl_163 Φ.c s ![1] k

def AuxNs3650 {E L : Type} [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L)
    (G : MvPolynomial (Fin 2) E) : Prop :=
  IntermediateField.adjoin E (Set.range z) = ⊤ ∧ G ≠ 0 ∧ aeval z G = 0 ∧ G.totalDegree ≤ n

def numberFieldMvpolyCoeffDef {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) : ℝ :=
  ∑ m ∈ G.support, logHeight₁ (G.coeff m)

def numberFieldMvpolyFinrankDef_65 (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F)
  S, finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
    AuxNs3650 n z G ∧ numberFieldMvpolyCoeffDef G ≤ bound S A A A

def auxDef_12322 : Prop := ∀ g : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, numberFieldFinrankCardDef_4 g 0 d (1 + ε) (1 + ε) B) →
  numberFieldMvpolyFinrankDef_65 g → auxDef_1824 g

end aux_sym_5167.AuxNs2369
