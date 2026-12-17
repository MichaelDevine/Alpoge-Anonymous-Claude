import Proofs.Measure.MeasureIntegralNumberField6
import Proofs.General.AuxDefs43

noncomputable section

open NumberField Module MeasureTheory Metric
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5246
open AuxNs3968 AuxNs3968.AuxNs204

def AuxNs923 {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def aux_decl_732 {E : Type} [Field E] (A : Subalgebra E E⸨X⸩) (S : Set E) (k : ℕ) (y z : E⸨X⸩) : Prop := y ∈ A ∧ z ∈ A ∧
  AuxNs2916 k y ∧ AuxNs2916 (k + 1) z ∧ AuxNs381 S y ∧ AuxNs381 S z ∧ ∀ a ∈ A, IsIntegral (Algebra.adjoin E {y}) a ∧
    ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z}

def AuxNs1905 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E), 0 < g → AuxNs923 g A → AuxNs2932 g v ι μ →
  ∃ (Ψ : F⸨X⸩ →+* E⸨X⸩) (J y z : E⸨X⸩), (∀ a : A, Ψ a.1 = ι a) ∧
    (∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) ∧
    (∀ (m : ℕ) (f : F⸨X⸩), (∀ n < 0, f.coeff n = 0) → (∀ n < 0, (Ψ f * J ^ m).coeff n = 0) ∧
      (Ψ f * J ^ m).coeff 0 = μ ^ m * algebraMap F E (f.coeff 0)) ∧
    aux_decl_732 (Algebra.adjoin E (Set.range ι)) {a | v a ≤ 1} (2 * g) y z

def AuxNs6739 : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : FinitePlace E),
  ∃ (B : Subalgebra E E⸨X⸩) (O : ValuationSubring E⸨X⸩), (∀ f, f ∈ B ↔ ∃ c, AuxNs381 {a | w a ≤ c} f) ∧
    (∀ f ∈ B, f ∈ O ↔ AuxNs381 {a | w a ≤ 1} f) ∧ (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧
    (∀ f ∈ B, LaurentSeries.derivative E f ∈ B) ∧
    ∀ u ∈ Subfield.closure (B : Set E⸨X⸩), LaurentSeries.derivative E u / u ∈ O

def numberFieldPlaceLaurentDef_10 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g m : ℕ)
  (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g →
  0 < m → AuxNs923 g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → AuxNs2932 g w.1 ι μ → IsPluriform2 m A η →
    auxDef_13581 m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def AuxNs1991 : Prop := ∃ (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ), (∀ f, AuxNs381 {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (ball 0 1))

def laurentComplexDistDef : Prop := ∀ (k : ℕ) (y z : ℂ⸨X⸩) (s s' a b : ℂ), AuxNs2916 k y → AuxNs2916 (k + 1) z →
  AuxNs381 {a | ‖a‖ ≤ 1} y → AuxNs381 {a | ‖a‖ ≤ 1} z → (∀ t ∈ ({s, s'} : Set ℂ), t ∈ ball (0 : ℂ) (1 / 50) \ {0} ∧
    HasSum (fun n : ℤ => y.coeff n * t ^ n) a ∧ HasSum (fun n : ℤ => z.coeff n * t ^ n) b) → s = s'

def auxDef_5085 : Prop := (∀ (f : ℂ → ℂ) (r p : ℝ), 0 < r → 0 < p → DifferentiableOn ℂ f (ball 0 r) →
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p) ∧
  ∀ (φ : ℂ → ℂ) (G : ℂ → ENNReal) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U → AEMeasurable G (volume.restrict U) →
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s

def placeLaurentRingHomDef_2 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g m : ℕ) (A : Subalgebra F F⸨X⸩)
  (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → AuxNs923 g A →
  AuxNs2932 g (InfinitePlace.mk σ).1 ι μ → IsPluriform2 m A η → HasUnitMass2 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def AuxNs2209 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  (∀ a : InfinitePlace F → ℝ, ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
    finrank F E * ∑ v : InfinitePlace F, v.mult * a v) ∧ ∃ r : FinitePlace E → FinitePlace F,
    (∀ w a, w (algebraMap F E a) ≤ 1 ↔ r w a ≤ 1) ∧ ∀ a : FinitePlace F → F, {v : FinitePlace F | v (a v) ≠ 1}.Finite →
      {w : FinitePlace E | w (algebraMap F E (a (r w))) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a (r w)))) = finrank F E * ∑ᶠ v : FinitePlace F, Real.log (v (a v))

def BaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (h : ℝ), AuxNs923 g A → AuxNs923 g (aux_sym_383 A E) ∧
    (auxDef_7252 g A h → auxDef_7252 g (aux_sym_383 A E) (finrank F E * h))

def auxDef_9334 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ), 0 < g →
  0 < m → AuxNs923 g A → auxDef_7252 g A h → FormsLe2 m A (m * (h + 4 * finrank ℚ F))

def auxDef_1828 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → PointHeightAt2 g r ε B → numberFieldPlaceLaurentDef_5 g r ε (B + 4 * r)

def auxDef_6607 : Prop := AuxNs66 → AuxNs1905

def auxDef_5712 : Prop := AuxNs1905 → AuxNs6739 → numberFieldPlaceLaurentDef_10

def auxDef_2957 : Prop := AuxNs1905 → AuxNs1991 → laurentComplexDistDef → auxDef_5085 → placeLaurentRingHomDef_2

def auxDef_2608 : Prop := AuxNs66 → AuxNs2209 → BaseChange

def auxDef_8843 : Prop := numberFieldPlaceLaurentDef_10 → placeLaurentRingHomDef_2 → AuxNs2209 → auxDef_9334

def auxDef_11195 : Prop := BaseChange → auxDef_9334 → auxDef_1828

structure AuxNs5867 : Prop where
  aux_sym_9277 : AuxNs6739
  convergent : AuxNs1991
  aux_sym_1484 : laurentComplexDistDef
  aux_sym_5298 : auxDef_5085
  aux_sym_7738 : AuxNs2209
  pull : auxDef_6607
  aux_sym_8041 : auxDef_5712
  aux_sym_2488 : auxDef_2957
  baseChange : auxDef_2608
  aux_sym_2039 : auxDef_8843
  aux_sym_5786 : auxDef_11195

theorem AuxNs5867.top (s : AuxNs5867) (c : AuxNs66) :
    auxDef_1828 := by
  have pull := s.pull c
  have aux_sym_8041 := s.aux_sym_8041 pull s.aux_sym_9277
  have aux_sym_2488 := s.aux_sym_2488 pull s.convergent s.aux_sym_1484 s.aux_sym_5298
  have baseChange := s.baseChange c s.aux_sym_7738
  have aux_sym_2039 := s.aux_sym_2039 aux_sym_8041 aux_sym_2488 s.aux_sym_7738
  have aux_sym_5786 := s.aux_sym_5786 baseChange aux_sym_2039
  exact aux_sym_5786

end aux_sym_5167.aux_sym_7962.AuxNs5246
