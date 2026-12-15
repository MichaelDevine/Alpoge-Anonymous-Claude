import Proofs.SchemesCurves.SmoothCurveJacobianWith

noncomputable section
namespace Arithmetic2.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def IsAmple {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ IsUnitAt y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ localRing z ∧ (IsUnitAt z (s / c z ^ m) → z ∈ O)

structure AbelianHeightsNs544 : Type 1 extends SchemesCurvesNs914 where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  mvpolyPolyDef_636 : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, IsUnitAt w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.MatrixLinearNs30 {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : SmoothCurve E
  p : C.X ⟶ P.C.X
  x : C.CoreArithmeticNs62
  y : Fin n → C.CoreArithmeticNs62
  change : IsSchemesCurvesEqPred p
  point : p x.polynomial_rings_prop_lem_22 = P.x.polynomial_rings_prop_lem_22
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).polynomial_rings_prop_lem_22

def IsPrimeSpectrumPropPred14 (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.MatrixLinearNs30 E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.MatrixLinearNs30 E n) S,
    finrank ℚ F ≤ d → P.C.genus = g → P.IsPolyPrimeSpectrumIdealMemPred S → Q σ S

namespace AbelianHeightsNs544
attribute [instance] closed etale
variable (Φ : AbelianHeightsNs544)

def log_eq_lem_2 (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def InjAbsStruct (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : SmoothCurve K) (x : C.CoreArithmeticNs62) (y : Fin n → C.CoreArithmeticNs62),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).polynomial_rings_prop_lem_22 ∈ Set.range Φ.z}.Finite

def IsSchemesCurvesPropPred96 {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := IsPrimeSpectrumPropPred14 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → IsImage (σ.x.1 ≫ i) s a → IsImage (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end AbelianHeightsNs544

def IsSchemesCurvesExistsPred102 (g n : ℕ) : Prop := ∀ (Φ : AbelianHeightsNs544) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), IsAmple Φ.π Φ.log_eq_lem_2 → Φ.InjAbsStruct n → 0 < k →
    IsPresentation Φ.log_eq_lem_2 s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.IsSchemesCurvesPropPred96 s r k g n d ε B

def SchemesCurvesStruct204 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.MatrixLinearNs30 E n → n = P.degree_2) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.MatrixLinearNs30 E' P.degree_2)

def IsSchemesCurvesExistsPred104 : Prop := ∃ (Φ : AbelianHeightsNs544) (s : Fin 2 → Φ.X.functionField), IsAmple Φ.π Φ.log_eq_lem_2 ∧
  Φ.InjAbsStruct 3 ∧ IsPresentation Φ.log_eq_lem_2 s ![1] 1 ∧ ∀ a : ℚ, a ≠ 0 → a ≠ 1 → ∃ (P : Pair ℚ) (σ : P.MatrixLinearNs30 ℚ 3) (t : _)
    (i : σ.C.X ⟶ Φ.X), P.C.genus = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
      IsImage (σ.x.1 ≫ i) s ![a, 1]

def IsFinrankLtPred (g n d : ℕ) (ε B : ℝ) : Prop := IsPrimeSpectrumPropPred14 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  SchemesCurvesNs96 σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def IsMvpolyPolyFinrankExistsPred60 {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} (Y : Set C.CoreArithmeticNs62) (n : ℕ) (H : ℝ) : Prop :=
  ∃ (E' L : Type) (_ : Field E') (_ : NumberField E') (_ : Field L) (_ : Algebra E E') (_ : Algebra E' L)
    (e : C.field →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E'),
    (∀ a, e (algebraMap E _ a) = algebraMap E' L (algebraMap E E' a)) ∧ IntermediateField.adjoin E' (Set.range e) = ⊤ ∧
    MatrixLinearNs1476 n z G ∧ Transcendental E' (z 0) ∧ logHeightSuppCoeffDef G ≤ finrank E E' * H ∧ ∀ y ∈ Y, ∃ W : ValuationSubring L,
      (∀ f, e f ∈ W ↔ f ∈ localRing y.polynomial_rings_prop_lem_22) ∧
        (z 0 ∉ W ∨ ∃ a, W.valuation (z 0 - algebraMap E' L a) < 1 ∧ logHeight₁ a ≤ finrank E E' * H)

def IsFinrankExistsPred22 (g n : ℕ) : Prop := ∀ d : ℕ, ∃ (N : ℕ) (A : ℝ), IsPrimeSpectrumPropPred14 g n d fun {F E} _ _ _ _ _ _ σ S =>
  IsMvpolyPolyFinrankExistsPred60 (insert σ.x (Set.range σ.y)) N (finrank F E * bound S A A A)

def IsSchemesCurvesExistsPred164 : Prop := ∀ g n : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, IsFinrankLtPred g n d ε B) → IsFinrankExistsPred22 g n →
  IsSchemesCurvesExistsPred102 g n

def FinrankStruct100 : Prop := ∀ (g n d : ℕ) (ε B : ℝ), 0 < g → FinrankStruct24 g n d ε B → IsFinrankLtPred g n d ε (B + 4 * d)

def IsSchemesCurvesExistsPred158 : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (d : ℕ) (ε B : ℝ), LineHeightWith n d (1 + ε) (1 + ε) B → IsFinrankLtPred 0 n d ε (B + 4 * d)) ∧
    ((∀ d : ℕ, ∃ B, LineHeightWith n d 2 2 B) → IsFinrankExistsPred22 0 n)

def IsSchemesCurvesExistsPred106 : Prop := ∀ n : ℕ, (∀ d : ℕ, ∃ B, FinrankStruct24 1 n d 1 B) → IsFinrankExistsPred22 1 n

def IsMvpolyPolyFinrankExistsPred4 (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F) S, finrank ℚ F ≤ d → C.genus = g → C.IsPolyPrimeSpectrumIdealMemPred S → ∃ z : Fin 2 → C.field,
    ∃ G : MvPolynomial (Fin 2) F, MatrixLinearNs1476 n z G ∧ Irreducible G ∧ logHeightSuppCoeffDef G ≤ bound S A A A

def IsWittSubspaceExistsPred214 : Prop := ∀ d n : ℕ, ∃ A : ℝ, ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicClosure ℚ)
  (G : MvPolynomial (Fin 2) E) (C : SmoothCurve (AlgebraicClosure ℚ)) (z : Fin 2 → C.field) (a : Fin 2 → E),
  finrank ℚ E ≤ d → 2 ≤ C.genus → MatrixLinearNs1476 n z (G.map i) → Irreducible (G.map i) →
  Transcendental (AlgebraicClosure ℚ) (z 0) → MvPolynomial.eval a G = 0 →
    ∀ j, logHeight₁ (a j) ≤ A * (logHeightSuppCoeffDef G + Real.log |(discr E : ℝ)| + 1)

def SchemesCurvesNs304 : Prop := ∀ g n : ℕ, 2 ≤ g → IsMvpolyPolyFinrankExistsPred4 g → IsWittSubspaceExistsPred214 → IsFinrankExistsPred22 g n

def IsSchemesCurvesExistsPred100 : Prop := ∃ Φ : SchemesCurvesNs914, IsSchemesCurvesExistsPred96 Φ.π Φ.c ∧ InjAbsStruct Φ.π ∧ ¬ Smooth Φ.π ∧
  ∃ (n n' : ℕ) (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField), IsPresentation Φ.c s r 1

end Arithmetic2.SmoothCurve
