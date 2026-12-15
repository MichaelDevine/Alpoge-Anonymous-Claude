import Proofs.WittSubspace.MilnorWoodPluriform
import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open NumberField Module MeasureTheory Metric
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
open Genus Genus.PolynomialRingsNs50

def CoreArithmeticEchelonNs {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def IsWittSubspacePropPred28 {E : Type} [Field E] (A : Subalgebra E E⸨X⸩) (S : Set E) (k : ℕ) (y z : E⸨X⸩) : Prop := y ∈ A ∧ z ∈ A ∧
  CoreArithmeticEchelonNs2 k y ∧ CoreArithmeticEchelonNs2 (k + 1) z ∧ ConvexMeasureNs78 S y ∧ ConvexMeasureNs78 S z ∧ ∀ a ∈ A, IsIntegral (Algebra.adjoin E {y}) a ∧
    ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z}

def MatrixLinearNs760 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E), 0 < g → CoreArithmeticEchelonNs g A → IsDisc g v ι μ →
  ∃ (Ψ : F⸨X⸩ →+* E⸨X⸩) (J y z : E⸨X⸩), (∀ a : A, Ψ a.1 = ι a) ∧
    (∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) ∧
    (∀ (m : ℕ) (f : F⸨X⸩), (∀ n < 0, f.coeff n = 0) → (∀ n < 0, (Ψ f * J ^ m).coeff n = 0) ∧
      (Ψ f * J ^ m).coeff 0 = μ ^ m * algebraMap F E (f.coeff 0)) ∧
    IsWittSubspacePropPred28 (Algebra.adjoin E (Set.range ι)) {a | v a ≤ 1} (2 * g) y z

def WittSubspaceNs1174 : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : FinitePlace E),
  ∃ (B : Subalgebra E E⸨X⸩) (O : ValuationSubring E⸨X⸩), (∀ f, f ∈ B ↔ ∃ c, ConvexMeasureNs78 {a | w a ≤ c} f) ∧
    (∀ f ∈ B, f ∈ O ↔ ConvexMeasureNs78 {a | w a ≤ 1} f) ∧ (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧
    (∀ f ∈ B, LaurentSeries.derivative E f ∈ B) ∧
    ∀ u ∈ Subfield.closure (B : Set E⸨X⸩), LaurentSeries.derivative E u / u ∈ O

def FinPlaceCoeffStruct2 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g m : ℕ)
  (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g →
  0 < m → CoreArithmeticEchelonNs g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsDisc g w.1 ι μ → IsPluriform m A η →
    IsIntegralForm m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def CoreArithmeticNs1096 : Prop := ∃ (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ), (∀ f, ConvexMeasureNs78 {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (ball 0 1))

def IsHasSumCoeffNormLePred : Prop := ∀ (k : ℕ) (y z : ℂ⸨X⸩) (s s' a b : ℂ), CoreArithmeticEchelonNs2 k y → CoreArithmeticEchelonNs2 (k + 1) z →
  ConvexMeasureNs78 {a | ‖a‖ ≤ 1} y → ConvexMeasureNs78 {a | ‖a‖ ≤ 1} z → (∀ t ∈ ({s, s'} : Set ℂ), t ∈ ball (0 : ℂ) (1 / 50) \ {0} ∧
    HasSum (fun n : ℤ => y.coeff n * t ^ n) a ∧ HasSum (fun n : ℤ => z.coeff n * t ^ n) b) → s = s'

def IsMatrixLinearExistsPred210 : Prop := (∀ (f : ℂ → ℂ) (r p : ℝ), 0 < r → 0 < p → DifferentiableOn ℂ f (ball 0 r) →
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p) ∧
  ∀ (φ : ℂ → ℂ) (G : ℂ → ENNReal) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U → AEMeasurable G (volume.restrict U) →
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s

def InfPlaceCoeffNormStruct2 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g m : ℕ) (A : Subalgebra F F⸨X⸩)
  (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → CoreArithmeticEchelonNs g A →
  IsDisc g (InfinitePlace.mk σ).1 ι μ → IsPluriform m A η → HasUnitMass m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def WittSubspaceNs360 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  (∀ a : InfinitePlace F → ℝ, ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
    finrank F E * ∑ v : InfinitePlace F, v.mult * a v) ∧ ∃ r : FinitePlace E → FinitePlace F,
    (∀ w a, w (algebraMap F E a) ≤ 1 ↔ r w a ≤ 1) ∧ ∀ a : FinitePlace F → F, {v : FinitePlace F | v (a v) ≠ 1}.Finite →
      {w : FinitePlace E | w (algebraMap F E (a (r w))) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a (r w)))) = finrank F E * ∑ᶠ v : FinitePlace F, Real.log (v (a v))

def BaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (h : ℝ), CoreArithmeticEchelonNs g A → CoreArithmeticEchelonNs g (extend_2 A E) ∧
    (HeightLe g A h → HeightLe g (extend_2 A E) (finrank F E * h))

def FinrankStruct100 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ), 0 < g →
  0 < m → CoreArithmeticEchelonNs g A → HeightLe g A h → FormsLe m A (m * (h + 4 * finrank ℚ F))

def IsWittSubspaceLtPred10 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → PointHeightAt g r ε B → FinPlaceDiscrFinrankStruct4 g r ε (B + 4 * r)

def IsWittSubspaceEqPred774 : Prop := ConvexMeasureNs20 → MatrixLinearNs760

def IsWittSubspaceEqPred652 : Prop := MatrixLinearNs760 → WittSubspaceNs1174 → FinPlaceCoeffStruct2

def IsWittSubspaceEqPred350 : Prop := MatrixLinearNs760 → CoreArithmeticNs1096 → IsHasSumCoeffNormLePred → IsMatrixLinearExistsPred210 → InfPlaceCoeffNormStruct2

def IsWittSubspaceEqPred294 : Prop := ConvexMeasureNs20 → WittSubspaceNs360 → BaseChange

def IsWittSubspaceEqPred1002 : Prop := FinPlaceCoeffStruct2 → InfPlaceCoeffNormStruct2 → WittSubspaceNs360 → FinrankStruct100

def IsWittSubspaceEqPred1256 : Prop := BaseChange → FinrankStruct100 → IsWittSubspaceLtPred10

structure WittSubspaceNs1034 : Prop where
  val_fld_5642 : WittSubspaceNs1174
  convergent : CoreArithmeticNs1096
  val_fld_708 : IsHasSumCoeffNormLePred
  artin_galois_eq_lem_4804 : IsMatrixLinearExistsPred210
  card_le_lem_860 : WittSubspaceNs360
  pull : IsWittSubspaceEqPred774
  val_fld_4884 : IsWittSubspaceEqPred652
  val_fld_1380 : IsWittSubspaceEqPred350
  baseChange : IsWittSubspaceEqPred294
  core_arithmetic_eq_lem_4318 : IsWittSubspaceEqPred1002
  val_fld_3428 : IsWittSubspaceEqPred1256

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (c : ConvexMeasureNs20) :
    IsWittSubspaceLtPred10 := by
  have pull := s.pull c
  have val_fld_4884 := s.val_fld_4884 pull s.val_fld_5642
  have val_fld_1380 := s.val_fld_1380 pull s.convergent s.val_fld_708 s.artin_galois_eq_lem_4804
  have baseChange := s.baseChange c s.card_le_lem_860
  have core_arithmetic_eq_lem_4318 := s.core_arithmetic_eq_lem_4318 val_fld_4884 val_fld_1380 s.card_le_lem_860
  have val_fld_3428 := s.val_fld_3428 baseChange core_arithmetic_eq_lem_4318
  exact val_fld_3428

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
