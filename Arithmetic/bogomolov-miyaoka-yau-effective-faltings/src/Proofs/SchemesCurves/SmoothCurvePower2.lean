import Proofs.AbelianHeights.SmoothCurvePolyPrimeSpectrum

noncomputable section
namespace Arithmetic2.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def power_2 (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def pluriformsOn (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • power_2 k m (u⁻¹ • D k K u)

end

def HasValue {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : SmoothCurve F)

def pluriforms (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, pluriformsOn F m (localRing y)

def mass_2 (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ HasValue q.1 t T ∧ HasValue q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def IsAbelianHeightsEqPred1194 (x : C.CoreArithmeticNs62) (t : C.field) : Prop := ∀ f, VanishesAt x.polynomial_rings_prop_lem_22 f ↔ ∃ a ∈ localRing x.polynomial_rings_prop_lem_22, f = t * a

def AbelianHeightsNs520 (x : C.CoreArithmeticNs62) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • power_2 F m (D F _ t) ∈ C.pluriforms T m ∧ VanishesAt x.polynomial_rings_prop_lem_22 (s - algebraMap F _ a) ∧ a ≠ 0

def SchemesCurvesNs96 [NumberField F] (x : C.CoreArithmeticNs62) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  IsAbelianHeightsEqPred1194 x t → (∀ v, AbelianHeightsNs520 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.mass_2 σ m (s v) t ≤ 1) →
  (∀ v, AbelianHeightsNs520 x T m t (s' v) (a' v) ∧ IsLogarithmic (s' v • power_2 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def IsSchemesCurvesEqPred {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def CanonicalHeightWith (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x' : C'.CoreArithmeticNs62) S,
  finrank ℚ F ≤ r → P.C.genus = g → P.Δ.card = n → P.degree_2 = n → IsSchemesCurvesEqPred p → p x'.polynomial_rings_prop_lem_22 = P.x.polynomial_rings_prop_lem_22 →
  P.IsPolyPrimeSpectrumIdealMemPred S → ∀ m : ℕ, 0 < m → SchemesCurvesNs96 x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

def BijStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (m : ℕ),
  (∀ x : C.CoreArithmeticNs62, ∃ t, IsAbelianHeightsEqPred1194 x t ∧ Transcendental F t) ∧ ∀ t : C.field, Transcendental F t →
    (Function.Bijective fun s : C.field => s • power_2 F m (D F _ t)) ∧ ∀ (σ : F →+* ℂ) (s s' t' : C.field), 0 < m →
      s • power_2 F m (D F _ t) = s' • power_2 F m (D F _ t') → C.mass_2 σ m s t = C.mass_2 σ m s' t'

def SchemesCurvesStruct40 : Prop := ∀ (F E : Type) [Field F] [PerfectField F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : SmoothCurve F), (∃ (C' : SmoothCurve E) (p : C'.X ⟶ C.X), IsSchemesCurvesEqPred p) ∧ ∀ (C' : SmoothCurve E)
    (p : C'.X ⟶ C.X), IsSchemesCurvesEqPred p → C'.genus = C.genus ∧ ∃ e : C.CoreArithmeticNs62 → C'.CoreArithmeticNs62,
      (∀ x, p ⁻¹' {x.polynomial_rings_prop_lem_22} = {(e x).polynomial_rings_prop_lem_22}) ∧ ∀ x j, IsArtinGaloisIffPred116 x j → ∃ j', IsArtinGaloisIffPred116 (e x) j' ∧
        regularOff j' = extend_2 (regularOff j) E ∧ ∀ y χ χ', CombinatoricsGraphAnalyticNs j y χ → (CombinatoricsGraphAnalyticNs j' (e y) χ' ↔
          ∀ (c : regularOff j) (c' : regularOff j'), c'.1 = c.1.map (algebraMap F E) → χ' c' = algebraMap F E (χ c))

def SchemesCurvesStruct120 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (x : C.CoreArithmeticNs62) j (n m : ℕ)
  (y : Fin n → C.CoreArithmeticNs62) (χ : Fin n → regularOff j →ₐ[F] F) (h : ℝ), IsArtinGaloisIffPred116 x j → 0 < m →
  (∀ i, CombinatoricsGraphAnalyticNs j (y i) (χ i)) → (SchemesCurvesNs96 x (.range fun i => (y i).polynomial_rings_prop_lem_22) m h ↔ PolarFormsLe m χ h)

def IsSchemesCurvesIffPred8 : Prop := ∀ (g r : ℕ) (a b B : ℝ), (CanonicalHeightWith g 0 r a b B ↔ HeightWith g r a b B) ∧
  ∀ n, CanonicalHeightWith g n r (1 + a) (1 + a) B ↔ FinrankInjStruct g n r a B

end Arithmetic2.SmoothCurve
