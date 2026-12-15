import Proofs.SchemesCurves.SmoothCurvePower2
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open LaurentSeries (derivative)
open scoped LaurentSeries TensorProduct ENNReal

section
variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K]

abbrev AbelianHeightsNs2 (σ : k →+* ℂ) : Type := {χ : K →+* ℂ // χ.comp (algebraMap k K) = σ}

variable {K} in
def IsNormSumIntegralEqPred (σ : k →+* ℂ) (m : ℕ) (s t : K) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ)

end

def SchemesCurvesStruct114 (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], IsFunctionField F K → P F K

def IsPrimePropPred18 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : K →ₐ[F] F⸨X⸩) (_ : K) (_ : ℕ),
    Prop) : Prop := SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ), (∃ z, (j z).order = 1) →
  Transcendental F t → 0 < m → P j t m

def MatrixLinearNs118 : Prop := SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t y u d : K) (χ₀ : AbelianHeightsNs2 K σ),
  Transcendental F t → IntermediateField.adjoin F {t, y} = ⊤ → D F K u = d • D F K t →
  ∃ (U V : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧ DifferentiableOn ℂ f U ∧
    (∀ χ : AbelianHeightsNs2 K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 u = f (χ.1 t) ∧ χ.1 d = deriv f (χ.1 t)) ∧
      ∀ z ∈ U, (∀ p : Polynomial F, p.eval₂ σ z = 0 → p = 0) → ∃ χ : AbelianHeightsNs2 K σ, χ.1 t = z ∧ χ.1 y ∈ V

def LinearRecurrenceNs140 : Prop := SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u s d : K), Transcendental F t → d ≠ 0 →
  D F K u = d • D F K t → ∃ (M : ℕ → Set ℂ) (f f' h : ℕ → ℂ → ℂ) (e : AbelianHeightsNs2 K σ ≃ Σ n, M n),
    (∀ n, MeasurableSet (M n) ∧ Set.InjOn (f n) (M n) ∧ ContinuousOn (h n) (M n) ∧ ContinuousOn (f' n) (M n) ∧
      ∀ z ∈ M n, HasDerivAt (f n) (f' n z) z) ∧ ∀ χ, χ.1 t = (e χ).2 ∧ χ.1 u = f (e χ).1 (e χ).2 ∧
        χ.1 d = f' (e χ).1 (e χ).2 ∧ χ.1 s = h (e χ).1 (e χ).2

def IsSchemesCurvesLtPred18 : Prop := SchemesCurvesStruct114 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (m : ℕ) (t u s d : K), 0 < m →
  Transcendental F t → D F K u = d • D F K t → IsNormSumIntegralEqPred σ m s u = IsNormSumIntegralEqPred σ m (s * d ^ m) t

def SchemesCurvesStruct102 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (σ : F →+* ℂ) (m : ℕ)
  (s t : C.field), C.mass_2 σ m s t = IsNormSumIntegralEqPred σ m s t

def IsArtinGaloisLePred26 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ (t : K) (m : ℕ), IsDerivCoeffExistsPred2 k t →
  (Function.Bijective fun s : K => s • power_2 k m (D k K t)) ∧
    ∀ d : Fin m → K, (tprod K fun i => d i • D k K t) = (∏ i, d i) • power_2 k m (D k K t)

def Chain2 : Prop := IsPrimePropPred18 fun {F K} _ _ _ _ j t _ => derivative F (j t) ≠ 0 ∧
  ∀ u d : K, D F K u = d • D F K t ↔ derivative F (j u) = j d * derivative F (j t)

def IsDerivIffPred : Prop := IsPrimePropPred18 fun {F K} _ _ _ _ j t m => ∀ (σ : F →+* ℂ) (s : K),
  HasUnitMass m (regularOff j) (j s * derivative F (j t) ^ m) σ ↔ IsNormSumIntegralEqPred σ m s t ≤ 1

def IsDerivIffPred2 : Prop := IsPrimePropPred18 fun {F K} _ _ _ _ j t m => ∀ (v : AbsoluteValue F ℝ) (s : K),
  IsIntegralForm m (regularOff j) (j s * derivative F (j t) ^ m) v ↔ IsLogarithmic (s • power_2 F m (D F K t)) v

def IsSchemesCurvesIffPred6 : Prop := IsMatrixLinearPropPred10 fun k K _ _ _ => ∀ (A : Subalgebra k K) (W : ValuationSubring K), ArtinGaloisStruct650 A →
  (A : Set K) ⊆ W → ∃ z ∈ A, IsDerivCoeffExistsPred2 k z ∧ ∀ (m : ℕ) (s : K),
    s • power_2 k m (D k K z) ∈ pluriformsOn k m (W : Set K) ↔ s ∈ W

def ArtinGaloisRegularNs : Prop := IsPrimePropPred18 fun {F K} _ _ _ _ j t m => ∀ s : K,
  s • power_2 F m (D F K t) ∈ pluriformsOn F m {f | 0 ≤ (j f).order} ↔ ∀ n < 0, (j s * derivative F (j t) ^ m).coeff n = 0

def IsDerivValIffPred : Prop := IsPrimePropPred18 fun {F K} _ _ _ _ j t m => ∀ (n : ℕ) (χ : Fin n → regularOff j →ₐ[F] F)
  (P : Fin n → ValuationSubring K), (∀ i, Over F (P i) ∧ ∀ f (c : regularOff j), j f = c.1 →
    (P i).valuation (f - algebraMap F K (χ i c)) < 1) → ∀ η, IsPolarForm m χ η ↔ ∃ s, η = j s * derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • power_2 F m (D F K t) ∈ pluriformsOn F m (W : Set K)

def CoeffStruct20 : Prop := ∀ (F : Type) [Field F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) j, IsArtinGaloisIffPred116 x j →
  (∀ t, IsAbelianHeightsEqPred1194 x t ↔ (j t).order = 1) ∧
    ∀ s a, VanishesAt x.polynomial_rings_prop_lem_22 (s - algebraMap F _ a) ↔ 0 ≤ (j s).order ∧ (j s).coeff 0 = a

def IsSchemesCurvesEqPred230 : Prop := IsArtinGaloisPropPred100 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ φ : K, Transcendental k φ →
  convex_measure_eq_lem_122 k' (algebraMap K K' φ) = Algebra.adjoin k' (algebraMap K K' '' convex_measure_eq_lem_122 k φ)

def IsSchemesCurvesIffPred42 : Prop := IsArtinGaloisPropPred100 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ j : K →ₐ[k] k⸨X⸩,
  (∃ z, (j z).order = 1) → ∃ j' : K' →ₐ[k'] k'⸨X⸩, (∀ f, j' (algebraMap K K' f) = (j f).map (algebraMap k k')) ∧
    regularOff j' = extend_2 (regularOff j) k' ∧ ∀ W : ValuationSubring K',
      (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) → ∀ f, f ∈ W ↔ 0 ≤ (j' f).order

def SchemesCurvesStruct134 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurve F) (C' : SmoothCurve E) (p : C'.X ⟶ C.X), IsSchemesCurvesEqPred p → ∃ i : C.field →+* C'.field,
    (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) ∧ IntermediateField.adjoin E (Set.range i) = ⊤ ∧
      ∀ y f, (i f ∈ localRing y ↔ f ∈ localRing (p y)) ∧ (VanishesAt y (i f) ↔ VanishesAt (p y) f)

def InjStruct60 : Prop := ∀ (F : Type) [Field F] (P : Pair F) (n : ℕ),
  Function.Injective (CoreArithmeticNs62.polynomial_rings_prop_lem_22 (C := P.C)) ∧ (P.Δ.card = n ∧ P.degree_2 = n ↔
    ∃ y : Fin n → P.C.CoreArithmeticNs62, Function.Injective y ∧ (P.Δ : Set P.C.X) = .range fun i => (y i).polynomial_rings_prop_lem_22)

end Arithmetic2.SmoothCurve
