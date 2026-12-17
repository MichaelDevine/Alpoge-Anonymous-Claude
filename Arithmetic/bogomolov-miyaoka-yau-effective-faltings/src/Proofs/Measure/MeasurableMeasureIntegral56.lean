import Proofs.Scheme.MeasureIntegralScheme2
import Proofs.General.AuxDefs38

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open LaurentSeries (derivative)
open scoped LaurentSeries TensorProduct ENNReal

section
variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K]

abbrev AuxNs43 (σ : k →+* ℂ) : Type := {χ : K →+* ℂ // χ.comp (algebraMap k K) = σ}

variable {K} in
def integralRingHomComplexDef (σ : k →+* ℂ) (m : ℕ) (s t : K) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : AuxNs43 K σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ)

end

def numberFieldDef_95 (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], auxDef_3164 F K → P F K

def auxDef_8277 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : K →ₐ[F] F⸨X⸩) (_ : K) (_ : ℕ),
    Prop) : Prop := numberFieldDef_95 fun F K _ _ _ _ => ∀ (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ), (∃ z, (j z).order = 1) →
  Transcendental F t → 0 < m → P j t m

def AuxNs364 : Prop := numberFieldDef_95 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t y u d : K) (χ₀ : AuxNs43 K σ),
  Transcendental F t → IntermediateField.adjoin F {t, y} = ⊤ → D F K u = d • D F K t →
  ∃ (U V : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧ DifferentiableOn ℂ f U ∧
    (∀ χ : AuxNs43 K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 u = f (χ.1 t) ∧ χ.1 d = deriv f (χ.1 t)) ∧
      ∀ z ∈ U, (∀ p : Polynomial F, p.eval₂ σ z = 0 → p = 0) → ∃ χ : AuxNs43 K σ, χ.1 t = z ∧ χ.1 y ∈ V

def AuxNs5779 : Prop := numberFieldDef_95 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u s d : K), Transcendental F t → d ≠ 0 →
  D F K u = d • D F K t → ∃ (M : ℕ → Set ℂ) (f f' h : ℕ → ℂ → ℂ) (e : AuxNs43 K σ ≃ Σ n, M n),
    (∀ n, MeasurableSet (M n) ∧ Set.InjOn (f n) (M n) ∧ ContinuousOn (h n) (M n) ∧ ContinuousOn (f' n) (M n) ∧
      ∀ z ∈ M n, HasDerivAt (f n) (f' n z) z) ∧ ∀ χ, χ.1 t = (e χ).2 ∧ χ.1 u = f (e χ).1 (e χ).2 ∧
        χ.1 d = f' (e χ).1 (e χ).2 ∧ χ.1 s = h (e χ).1 (e χ).2

def ringHomComplexDef_60 : Prop := numberFieldDef_95 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (m : ℕ) (t u s d : K), 0 < m →
  Transcendental F t → D F K u = d • D F K t → integralRingHomComplexDef σ m s u = integralRingHomComplexDef σ m (s * d ^ m) t

def numberFieldRingHomComplexDef_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) (σ : F →+* ℂ) (m : ℕ)
  (s t : C.field), C.aux_sym_127 σ m s t = integralRingHomComplexDef σ m s t

def auxDef_2810 : Prop := auxDef_1330 fun k K _ _ _ => ∀ (t : K) (m : ℕ), auxDef_12956 k t →
  (Function.Bijective fun s : K => s • aux_decl_196 k m (D k K t)) ∧
    ∀ d : Fin m → K, (tprod K fun i => d i • D k K t) = (∏ i, d i) • aux_decl_196 k m (D k K t)

def AuxNs423 : Prop := auxDef_8277 fun {F K} _ _ _ _ j t _ => derivative F (j t) ≠ 0 ∧
  ∀ u d : K, D F K u = d • D F K t ↔ derivative F (j u) = j d * derivative F (j t)

def ringHomComplexDef_25 : Prop := auxDef_8277 fun {F K} _ _ _ _ j t m => ∀ (σ : F →+* ℂ) (s : K),
  HasUnitMass2 m (regularOff_2 j) (j s * derivative F (j t) ^ m) σ ↔ integralRingHomComplexDef σ m s t ≤ 1

def auxDef_9860 : Prop := auxDef_8277 fun {F K} _ _ _ _ j t m => ∀ (v : AbsoluteValue F ℝ) (s : K),
  auxDef_13581 m (regularOff_2 j) (j s * derivative F (j t) ^ m) v ↔ IsLogarithmic2 (s • aux_decl_196 F m (D F K t)) v

def subalgebraDef_4 : Prop := auxDef_1330 fun k K _ _ _ => ∀ (A : Subalgebra k K) (W : ValuationSubring K), SubalgebraStruct2 A →
  (A : Set K) ⊆ W → ∃ z ∈ A, auxDef_12956 k z ∧ ∀ (m : ℕ) (s : K),
    s • aux_decl_196 k m (D k K z) ∈ pluriformsOn_2 k m (W : Set K) ↔ s ∈ W

def AuxNs2595 : Prop := auxDef_8277 fun {F K} _ _ _ _ j t m => ∀ s : K,
  s • aux_decl_196 F m (D F K t) ∈ pluriformsOn_2 F m {f | 0 ≤ (j f).order} ↔ ∀ n < 0, (j s * derivative F (j t) ^ m).coeff n = 0

def algHomDef_57 : Prop := auxDef_8277 fun {F K} _ _ _ _ j t m => ∀ (n : ℕ) (χ : Fin n → regularOff_2 j →ₐ[F] F)
  (P : Fin n → ValuationSubring K), (∀ i, Over F (P i) ∧ ∀ f (c : regularOff_2 j), j f = c.1 →
    (P i).valuation (f - algebraMap F K (χ i c)) < 1) → ∀ η, IsPolarForm2 m χ η ↔ ∃ s, η = j s * derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • aux_decl_196 F m (D F K t) ∈ pluriformsOn_2 F m (W : Set K)

def algHomCoeffDef_3 : Prop := ∀ (F : Type) [Field F] (C : AuxNs2369 F) (x : C.AuxStruct13) j, laurentAlgHomDef_15 x j →
  (∀ t, auxDef_14182 x t ↔ (j t).order = 1) ∧
    ∀ s a, AuxNs4283 x.aux_decl_415 (s - algebraMap F _ a) ↔ 0 ≤ (j s).order ∧ (j s).coeff 0 = a

def algHomDef_157 : Prop := algHomDef_160 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ φ : K, Transcendental k φ →
  aux_sym_354 k' (algebraMap K K' φ) = Algebra.adjoin k' (algebraMap K K' '' aux_sym_354 k φ)

def laurentAlgHomDef_17 : Prop := algHomDef_160 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ j : K →ₐ[k] k⸨X⸩,
  (∃ z, (j z).order = 1) → ∃ j' : K' →ₐ[k'] k'⸨X⸩, (∀ f, j' (algebraMap K K' f) = (j f).map (algebraMap k k')) ∧
    regularOff_2 j' = aux_sym_383 (regularOff_2 j) k' ∧ ∀ W : ValuationSubring K',
      (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) → ∀ f, f ∈ W ↔ 0 ≤ (j' f).order

def intermediateFieldRingHomAlgHomDef_6 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : AuxNs2369 F) (C' : AuxNs2369 E) (p : C'.X ⟶ C.X), schemeAlgHomDef p → ∃ i : C.field →+* C'.field,
    (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) ∧ IntermediateField.adjoin E (Set.range i) = ⊤ ∧
      ∀ y f, (i f ∈ aux_sym_5398 y ↔ f ∈ aux_sym_5398 (p y)) ∧ (AuxNs4283 y (i f) ↔ AuxNs4283 (p y) f)

def cardDef_137 : Prop := ∀ (F : Type) [Field F] (P : Pair F) (n : ℕ),
  Function.Injective (AuxStruct13.aux_decl_415 (C := P.C)) ∧ (P.Δ.card = n ∧ P.aux_sym_327 = n ↔
    ∃ y : Fin n → P.C.AuxStruct13, Function.Injective y ∧ (P.Δ : Set P.C.X) = .range fun i => (y i).aux_decl_415)

end aux_sym_5167.AuxNs2369
