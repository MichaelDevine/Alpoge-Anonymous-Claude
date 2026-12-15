import Proofs.ConvexMeasure.MilnorWoodArtinGaloisDefs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

def SchemesCurvesNs708 : Prop := ∀ (n : ℕ) (O : Set (Space2 n)) (h : Space2 n → ℂ), IsOpen O → IsPreconnected O →
  DifferentiableOn ℂ h O → (∃ ξ ∈ O, h ξ ≠ 0) → O ⊆ closure {ξ ∈ O | h ξ ≠ 0} ∧ volume {ξ ∈ O | h ξ = 0} = 0 ∧
    IsPreconnected {ξ ∈ O | h ξ ≠ 0}

def Liouville : Prop := ∀ (n m : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (f : Space2 n → ℂ) (C : ℝ), Δ ≠ 0 →
  DifferentiableOn ℂ f {ξ | MvPolynomial.eval ξ Δ ≠ 0} →
  (∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → ‖f ξ‖ ^ 2 ≤ C * (1 + matrixNormSumDef ξ) ^ m) → ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree ≤ m ∧ ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → f ξ = MvPolynomial.eval ξ Q

def HeightGap : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c > (0 : ℝ), ∀ ξ,
  c * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + matrixNormSumDef ξ) ^ Δ.totalDegree ∧
    ∀ ζ ∈ closedBall ξ (c * ‖MvPolynomial.eval ξ Δ‖ / (1 + matrixNormSumDef ξ) ^ Δ.totalDegree),
      2 * ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ ‖MvPolynomial.eval ξ Δ‖

def IsMvpolyPolyProdExistsPred6 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n), U.IsMvpolyPolyAbsNeZeroPred2 →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.MatrixLinearNs1264 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.MatrixLinearNs1264 f → U.MatrixLinearNs1264 g → U.MatrixLinearNs1264 (f + g) ∧ U.MatrixLinearNs1264 (f * g)) ∧
  (∀ f g, U.MatrixLinearNs1264 f → EqOn f g U.Ω → U.MatrixLinearNs1264 g) ∧
  ∀ f, U.MatrixLinearNs1264 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.abs_le_lem_6 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)

def IsMvpolyPolyTotDegExistsPred22 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (r : ℕ) (W : Fin r → X → ℂ),
  U.IsMvpolyPolyAbsNeZeroPred2 → (∀ i, U.MatrixLinearNs1264 (W i)) → (∀ x ∈ U.Ω, 0 < cont_measurable_norm_eq_lem W x) → ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a ≤ C * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) * cont_measurable_norm_eq_lem W x

def IsNormEventuallyPred2 : Prop := ∀ (T : Finset ℂ) (u : ℂ → ℝ) (m : ℕ) (b C : ℝ), (∀ s ∈ T, 1 < ‖s‖) →
  (∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = cont_measurable_norm_eq_lem f z) →
  (∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) → (∀ s, ‖s‖ = 1 → u s ≤ b) → ∀ s ∉ T, 1 ≤ ‖s‖ → u s ≤ b * ‖s‖ ^ (2 * m)

def IsMvpolyPolyTotDegExistsPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (B : X → ℝ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.MatrixLinearNs220 B → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ ξ r σ, U.IsDiffOnDiffMemPred (ball ξ r) σ →
    r ≤ c * (‖MvPolynomial.eval ξ U.Δ‖ / (1 + matrixNormSumDef ξ) ^ (U.Δ.totalDegree + 1)) ^ a →
      ∀ ζ ∈ ball ξ r, |B (σ ζ) - B (σ ξ)| ≤ 1

def Algebraic2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (h : X → ℂ), U.IsMatrixLinearEqPred1430 →
  U.MatrixLinearNs1264 h → (∀ f : Fin (n + 1) → X → ℂ, (∀ i, U.MatrixLinearNs1264 (f i)) → ¬ U.Indep f h) ∧
  ∀ (f : Fin n → X → ℂ) (g g' : X → ℂ), (∀ i, U.MatrixLinearNs1264 (f i)) → U.Indep f h → U.MatrixLinearNs1264 g → U.MatrixLinearNs1264 g' →
    (∃ x ∈ U.Ω, g' x ≠ 0) → ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ g' x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) ≠ 0

def IsDerivExistsPred6 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (f : X → ℂ), U.IsMvpolyPolyAbsNeZeroPred2 →
  U.MatrixLinearNs1264 f → ∃ D : Fin n → X → ℂ, (∀ j, U.MatrixLinearNs1264 (D j)) ∧ ∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ ξ ∈ O, ∀ j,
    fderiv ℂ (f ∘ σ) ξ (Pi.single j 1) = D j (σ ξ)

def core_arithmetic_prop_lem_2 {X : Type} {n : ℕ} (U V : MatrixLinearNs626 X n) : MatrixLinearNs626 X n := ⟨V.Ω, U.p, U.Δ⟩

def IsPolynomialRingsIffPred4 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : MatrixLinearNs626 X n) (J : X → ℂ), U.IsMatrixLinearEqPred1430 →
  U.IsCoeffEqZeroPred6 V J → V.IsMatrixLinearEqPred1430 ∧ U.Ω ⊆ closure V.Ω ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.AbelianHeightsNs8 π d → V.AbelianHeightsNs8 π d ∧
    π ⁻¹' U.Ω ⊆ closure (π ⁻¹' V.Ω) ∧ (∀ f, ((core_arithmetic_prop_lem_2 U V).pull π).ComplexAnalyticNs154 f ↔ (V.pull π).ComplexAnalyticNs154 f) ∧
      ∀ f, (U.pull π).MatrixLinearNs1264 f → (V.pull π).MatrixLinearNs1264 f

def IsContNormEqPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : MatrixLinearNs626 X n) (J : X → ℂ), U.IsMatrixLinearEqPred1430 →
  U.IsCoeffEqZeroPred6 V J → ∀ g : X → ℝ≥0∞, ContinuousOn g V.Ω → V.mass_2 g = U.mass_2 fun x => ‖J x‖ₑ ^ 2 * g x

def ComplexAnalyticNs68 : Prop := ∀ (Y : Type) [TopologicalSpace Y] (q : Y → ℂ) (r : ℝ), 0 < r →
  IsCoveringMapOn q (ball 0 r \ {0}) → (∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) →
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → Y), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (IsNormAbsNeZeroPred2 (e i) r) ∧
      ∀ s ∈ IsNormAbsNeZeroPred2 (e i) r, q (σ i s) = s ^ e i) ∧
      ∀ x, q x ∈ ball (0 : ℂ) r \ {0} → ∃! z : Fin k × ℂ, z.2 ∈ IsNormAbsNeZeroPred2 (e z.1) r ∧ σ z.1 z.2 = x

def ContDerivNormStruct : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r →
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.mass_2 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in IsNormAbsNeZeroPred2 (e i) (r / 2), g (σ i s) * ‖deriv (convexMeasureDef_864 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def MvpolyPolyContStruct : Prop := ∀ (X : Type) [TopologicalSpace X] (C : MatrixLinearNs626 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.IsMvpolyPolyAbsNeZeroPred2 → C.IsConvexMeasurePropPred2 β e σ r →
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, IsLogNormAbsEventuallyPred (σ i) φ (a i)) → C.IsMvpolyPolyLogExistsPred16 φ (-∑ i, a i)) ∧
  ∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.deg_ne_lem

def IsPolynomialRingsEqPred1238 : Prop := CoreArithmeticStruct526 → IsDiffOnDiffNormExistsPred14 → SchemesCurvesNs708

def IsPolynomialRingsEqPred250 : Prop := CoreArithmeticStruct526 → IsDiffOnDiffNormExistsPred14

def IsPolynomialRingsEqPred500 : Prop := SchemesCurvesNs708 → IsMvpolyPolyDerivNeZeroPred

def IsPolynomialRingsEqPred1240 : Prop := IsMvpolyPolyDerivNeZeroPred → ConvexMeasureNs414

def IsCoreArithmeticEqPred288 : Prop := IsMvpolyPolyDerivNeZeroPred → CoreArithmeticNs3562

def IsCoreArithmeticEqPred1858 : Prop := CoreArithmeticStruct526 → SchemesCurvesNs708 → IsDiffOnDiffNormExistsPred14 → Liouville

def IsPolynomialRingsEqPred1352 : Prop := IsMvpolyPolyDerivNeZeroPred → Liouville → IsMvpolyPolyProdExistsPred6

def IsPolynomialRingsEqPred90 : Prop := IsMvpolyPolyDerivNeZeroPred → Liouville → IsMvpolyPolyProdExistsPred6 → IsMvpolyPolyTotDegExistsPred22

def IsPolynomialRingsEqPred1584 : Prop := IsMvpolyPolyDerivNeZeroPred → IsMvpolyPolyProdExistsPred6 → IsMvpolyPolyTotDegExistsPred22 → IsMvpolyPolyProdExistsPred2

def IsPolynomialRingsEqPred974 : Prop := SchemesCurvesNs708 → IsMvpolyPolyDerivNeZeroPred → IsMvpolyPolyMatrixExistsPred160

def IsPolynomialRingsEqPred492 : Prop := IsMvpolyPolyMatrixExistsPred160 → IsSumFrequentlyPred

def IsPolynomialRingsEqPred876 : Prop := IsMvpolyPolyDerivNeZeroPred → IsNormEventuallyPred2 → IsMvpolyPolyNormNeZeroPred

def IsPolynomialRingsEqPred650 : Prop := CoreArithmeticStruct526 → IsMvpolyPolyDerivNeZeroPred → HeightGap → IsMvpolyPolyTotDegExistsPred22 → IsMvpolyPolyTotDegExistsPred

def IsCoreArithmeticEqPred640 : Prop := CoreArithmeticStruct526 → IsMvpolyPolyDerivNeZeroPred → HeightGap → IsMvpolyPolyTotDegExistsPred → IsDerivTotDegNormExistsPred

def IsPolynomialRingsEqPred572 : Prop := CoreArithmeticStruct526 → IsMvpolyPolyDerivNeZeroPred → IsMvpolyPolySubmoduleEventuallyPred

def IsPolynomialRingsEqPred1018 : Prop := IsMvpolyPolyDerivNeZeroPred → ConvexMeasureNs414 → IsMvpolyPolyProdExistsPred2 → IsMvpolyPolyNormNeZeroPred → IsDerivTotDegNormExistsPred → IsMvpolyPolySubmoduleEventuallyPred → IsSubmoduleExistsPred86

def IsArtinGaloisEqPred292 : Prop := IsMvpolyPolyDerivNeZeroPred → IsMvpolyPolyProdExistsPred6 → Algebraic2

def IsPolynomialRingsEqPred912 : Prop := CoreArithmeticStruct526 → IsMvpolyPolyDerivNeZeroPred → HeightGap → IsDerivExistsPred6

def IsPolynomialRingsEqPred538 : Prop := CoreArithmeticStruct526 → SchemesCurvesNs708 → IsMvpolyPolyDerivNeZeroPred → CoreArithmeticNs3562 → IsMvpolyPolyProdExistsPred2 → IsPolynomialRingsIffPred4

def IsPolynomialRingsEqPred1234 : Prop := IsMvpolyPolyDerivNeZeroPred → ConvexMeasureNs414 → IsPolynomialRingsIffPred4 → IsContNormEqPred

def IsCoreArithmeticEqPred898 : Prop := IsMvpolyPolyDerivNeZeroPred → ConvexMeasureNs414 → CoreArithmeticNs3562 → IsDiffOnDiffNormExistsPred14 → IsPolynomialRingsIffPred4 → IsContNormEqPred → IdealCoeffStruct

def IsPolynomialRingsEqPred530 : Prop := CoreArithmeticStruct526 → IsMvpolyPolyDerivNeZeroPred → IsMvpolyPolyProdExistsPred2 → Algebraic2 → IsDerivExistsPred6 → IsConvexMeasureExistsPred156

def IsPolynomialRingsEqPred1252 : Prop := IsMvpolyPolyDerivNeZeroPred → IsMvpolyPolyProdExistsPred2 → Algebraic2 → IsConvexMeasureExistsPred156 → IsCoreArithmeticEqPred2592

def IsPolynomialRingsEqPred1044 : Prop := ComplexAnalyticNs68 → ConvexMeasureStruct132

def IsPolynomialRingsEqPred114 : Prop := IsMvpolyPolyDerivNeZeroPred → ConvexMeasureNs414 → ContDerivNormStruct

def IsPolynomialRingsEqPred1384 : Prop := IsMvpolyPolyDerivNeZeroPred → MvpolyPolyContStruct

def IsPolynomialRingsEqPred1408 : Prop := IsMvpolyPolyDerivNeZeroPred → ContDerivNormStruct → MvpolyPolyContStruct → DiffOnDiffContStruct

def IsPolynomialRingsEqPred1618 : Prop := IsMvpolyPolyDerivNeZeroPred → CoreArithmeticNs3562 → IsMvpolyPolyProdExistsPred2 → ConvexMeasureStruct132 → DiffOnDiffContStruct → LogNormStruct2

structure WittSubspaceNs1034 : Prop where
  abelian_heights_eq_lem_3072 : HeightGap
  val_fld_1902 : IsNormEventuallyPred2
  val_fld_928 : ComplexAnalyticNs68
  core_arithmetic_eq_lem_16682 : IsPolynomialRingsEqPred1238
  val_fld_2378 : IsPolynomialRingsEqPred250
  val_fld_2658 : IsPolynomialRingsEqPred500
  val_fld_4658 : IsPolynomialRingsEqPred1240
  core_arithmetic_eq_lem_7342 : IsCoreArithmeticEqPred288
  liouville : IsCoreArithmeticEqPred1858
  val_fld_986 : IsPolynomialRingsEqPred1352
  val_fld_4296 : IsPolynomialRingsEqPred90
  val_fld_2248 : IsPolynomialRingsEqPred1584
  val_fld_286 : IsPolynomialRingsEqPred974
  val_fld_554 : IsPolynomialRingsEqPred492
  bernstein : IsPolynomialRingsEqPred876
  oscillation : IsPolynomialRingsEqPred650
  pointwise : IsCoreArithmeticEqPred640
  val_fld_464 : IsPolynomialRingsEqPred572
  val_fld_2340 : IsPolynomialRingsEqPred1018
  core_arithmetic_prop_lem_1492 : IsArtinGaloisEqPred292
  matrixDef_888 : IsPolynomialRingsEqPred912
  val_fld_4306 : IsPolynomialRingsEqPred538
  val_fld_1304 : IsPolynomialRingsEqPred1234
  val_fld_4804 : IsCoreArithmeticEqPred898
  val_fld_3178 : IsPolynomialRingsEqPred530
  mvpoly_poly_exists_lem_94 : IsPolynomialRingsEqPred1252
  val_fld_4994 : IsPolynomialRingsEqPred1044
  val_fld_3714 : IsPolynomialRingsEqPred114
  val_fld_448 : IsPolynomialRingsEqPred1384
  val_fld_3106 : IsPolynomialRingsEqPred1408
  val_fld_1246 : IsPolynomialRingsEqPred1618

theorem WittSubspaceNs1034.witt_subspace_eq_of_mvpoly_poly_lem_350 (s : WittSubspaceNs1034) (k : CoreArithmeticStruct526) : CoreArithmeticNs134 := by
  have rem := s.val_fld_2378 k
  have IsSchemesCurvesNeZeroPred10 := s.core_arithmetic_eq_lem_16682 k rem
  have sh := s.val_fld_2658 IsSchemesCurvesNeZeroPred10
  have matrix_eq_lem_2602 := s.val_fld_4658 sh
  have co := s.core_arithmetic_eq_lem_7342 sh
  have li := s.liouville k IsSchemesCurvesNeZeroPred10 rem
  have artin_galois_iff_lem_86 := s.val_fld_986 sh li
  have fl := s.val_fld_4296 sh li artin_galois_iff_lem_86
  have mvpolyPolyDef_182 := s.val_fld_2248 sh artin_galois_iff_lem_86 fl
  have sl := s.val_fld_286 IsSchemesCurvesNeZeroPred10 sh
  have be := s.bernstein sh s.val_fld_1902
  have tensorPower := s.pointwise k sh s.abelian_heights_eq_lem_3072 (s.oscillation k sh s.abelian_heights_eq_lem_3072 fl)
  have matrix_linear_eq_lem_534 := s.val_fld_464 k sh
  have al := s.core_arithmetic_prop_lem_1492 sh artin_galois_iff_lem_86
  have ch := s.val_fld_4306 k IsSchemesCurvesNeZeroPred10 sh co mvpolyPolyDef_182
  have re := s.val_fld_3178 k sh mvpolyPolyDef_182 al (s.matrixDef_888 k sh s.abelian_heights_eq_lem_3072)
  have en := s.val_fld_4994 s.val_fld_928
  have el := s.val_fld_3106 sh (s.val_fld_3714 sh matrix_eq_lem_2602) (s.val_fld_448 sh)
  exact ⟨k, sh, matrix_eq_lem_2602, co, sl, s.val_fld_554 sl, rem, mvpolyPolyDef_182, be, tensorPower, s.val_fld_2340 sh matrix_eq_lem_2602 mvpolyPolyDef_182 be tensorPower matrix_linear_eq_lem_534,
    s.val_fld_4804 sh matrix_eq_lem_2602 co rem ch (s.val_fld_1304 sh matrix_eq_lem_2602 ch), re, s.mvpoly_poly_exists_lem_94 sh mvpolyPolyDef_182 al re, en, el,
    s.val_fld_1246 sh co mvpolyPolyDef_182 en el, matrix_linear_eq_lem_534⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
