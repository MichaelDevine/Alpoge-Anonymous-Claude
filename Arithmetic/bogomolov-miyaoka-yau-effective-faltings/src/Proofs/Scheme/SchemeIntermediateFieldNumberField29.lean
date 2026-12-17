import Proofs.Scheme.SchemeIntermediateFieldNumberField30

noncomputable section
namespace aux_sym_5167.AuxNs2369
open CategoryTheory AlgebraicGeometry Module NumberField Height

def schemeDef_130 {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ AuxNs5534 y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ aux_sym_5398 z ∧ (AuxNs5534 z (s / c z ^ m) → z ∈ O)

structure AuxStruct323 : Type 1 extends AuxStruct314 where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  aux_sym_4716 : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, AuxNs5534 w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.AuxStruct11 {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : AuxNs2369 E
  p : C.X ⟶ P.C.X
  x : C.AuxStruct13
  y : Fin n → C.AuxStruct13
  change : schemeAlgHomDef p
  point : p x.aux_decl_415 = P.x.aux_decl_415
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).aux_decl_415

def numberFieldFinrankFinsetDef_16 (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.AuxStruct11 E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.AuxStruct11 E n) S,
    finrank ℚ F ≤ d → P.C.aux_sym_2928 = g → P.finsetDef_191 S → Q σ S

namespace AuxStruct323
attribute [instance] closed etale
variable (Φ : AuxStruct323)

def aux_decl_95 (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def schemeDef_181 (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : AuxNs2369 K) (x : C.AuxStruct13) (y : Fin n → C.AuxStruct13),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).aux_decl_415 ∈ Set.range Φ.z}.Finite

def finrankDef_64 {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := numberFieldFinrankFinsetDef_16 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → auxDef_197 (σ.x.1 ≫ i) s a → auxDef_197 (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end AuxStruct323

def auxDef_8303 (g n : ℕ) : Prop := ∀ (Φ : AuxStruct323) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), schemeDef_130 Φ.π Φ.aux_decl_95 → Φ.schemeDef_181 n → 0 < k →
    aux_decl_163 Φ.aux_decl_95 s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.finrankDef_64 s r k g n d ε B

def numberFieldDef_155 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.AuxStruct11 E n → n = P.aux_sym_327) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.AuxStruct11 E' P.aux_sym_327)

def auxDef_8606 : Prop := ∃ (Φ : AuxStruct323) (s : Fin 2 → Φ.X.functionField), schemeDef_130 Φ.π Φ.aux_decl_95 ∧
  Φ.schemeDef_181 3 ∧ aux_decl_163 Φ.aux_decl_95 s ![1] 1 ∧ ∀ a : ℚ, a ≠ 0 → a ≠ 1 → ∃ (P : Pair ℚ) (σ : P.AuxStruct11 ℚ 3) (t : _)
    (i : σ.C.X ⟶ Φ.X), P.C.aux_sym_2928 = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
      auxDef_197 (σ.x.1 ≫ i) s ![a, 1]

def finrankDef_22 (g n d : ℕ) (ε B : ℝ) : Prop := numberFieldFinrankFinsetDef_16 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  AuxNs785 σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def intermediateFieldNumberFieldMvpolyDef_8 {E : Type} [Field E] [NumberField E] {C : AuxNs2369 E} (Y : Set C.AuxStruct13) (n : ℕ) (H : ℝ) : Prop :=
  ∃ (E' L : Type) (_ : Field E') (_ : NumberField E') (_ : Field L) (_ : Algebra E E') (_ : Algebra E' L)
    (e : C.field →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E'),
    (∀ a, e (algebraMap E _ a) = algebraMap E' L (algebraMap E E' a)) ∧ IntermediateField.adjoin E' (Set.range e) = ⊤ ∧
    AuxNs3650 n z G ∧ Transcendental E' (z 0) ∧ numberFieldMvpolyCoeffDef G ≤ finrank E E' * H ∧ ∀ y ∈ Y, ∃ W : ValuationSubring L,
      (∀ f, e f ∈ W ↔ f ∈ aux_sym_5398 y.aux_decl_415) ∧
        (z 0 ∉ W ∨ ∃ a, W.valuation (z 0 - algebraMap E' L a) < 1 ∧ logHeight₁ a ≤ finrank E E' * H)

def finrankDef_13 (g n : ℕ) : Prop := ∀ d : ℕ, ∃ (N : ℕ) (A : ℝ), numberFieldFinrankFinsetDef_16 g n d fun {F E} _ _ _ _ _ _ σ S =>
  intermediateFieldNumberFieldMvpolyDef_8 (insert σ.x (Set.range σ.y)) N (finrank F E * bound S A A A)

def auxDef_14200 : Prop := ∀ g n : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, finrankDef_22 g n d ε B) → finrankDef_13 g n →
  auxDef_8303 g n

def auxDef_9334 : Prop := ∀ (g n d : ℕ) (ε B : ℝ), 0 < g → numberFieldFinrankDef_27 g n d ε B → finrankDef_22 g n d ε (B + 4 * d)

def auxDef_13746 : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (d : ℕ) (ε B : ℝ), numberFieldPolyFinrankDef_21 n d (1 + ε) (1 + ε) B → finrankDef_22 0 n d ε (B + 4 * d)) ∧
    ((∀ d : ℕ, ∃ B, numberFieldPolyFinrankDef_21 n d 2 2 B) → finrankDef_13 0 n)

def auxDef_8771 : Prop := ∀ n : ℕ, (∀ d : ℕ, ∃ B, numberFieldFinrankDef_27 1 n d 1 B) → finrankDef_13 1 n

def numberFieldMvpolyFinrankDef_6 (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F) S, finrank ℚ F ≤ d → C.aux_sym_2928 = g → C.finsetDef_191 S → ∃ z : Fin 2 → C.field,
    ∃ G : MvPolynomial (Fin 2) F, AuxNs3650 n z G ∧ Irreducible G ∧ numberFieldMvpolyCoeffDef G ≤ bound S A A A

def auxDef_9408 : Prop := ∀ d n : ℕ, ∃ A : ℝ, ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicClosure ℚ)
  (G : MvPolynomial (Fin 2) E) (C : AuxNs2369 (AlgebraicClosure ℚ)) (z : Fin 2 → C.field) (a : Fin 2 → E),
  finrank ℚ E ≤ d → 2 ≤ C.aux_sym_2928 → AuxNs3650 n z (G.map i) → Irreducible (G.map i) →
  Transcendental (AlgebraicClosure ℚ) (z 0) → MvPolynomial.eval a G = 0 →
    ∀ j, logHeight₁ (a j) ≤ A * (numberFieldMvpolyCoeffDef G + Real.log |(discr E : ℝ)| + 1)

def AuxNs2203 : Prop := ∀ g n : ℕ, 2 ≤ g → numberFieldMvpolyFinrankDef_6 g → auxDef_9408 → finrankDef_13 g n

def auxDef_7950 : Prop := ∃ Φ : AuxStruct314, auxDef_7456 Φ.π Φ.c ∧ schemeDef_181 Φ.π ∧ ¬ Smooth Φ.π ∧
  ∃ (n n' : ℕ) (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField), aux_decl_163 Φ.c s r 1

end aux_sym_5167.AuxNs2369
