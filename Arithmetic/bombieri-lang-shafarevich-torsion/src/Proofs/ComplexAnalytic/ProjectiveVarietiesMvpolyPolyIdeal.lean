import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal

noncomputable section

open MvPolynomial Metric Arithmetic2 Arithmetic2.V.SchemeSetting Arithmetic2.Hyperbolic

namespace ProjectiveVarieties

def IsMvpolyPolyIdealExistsPred154 (a b : ℕ) : Prop := ∀ (N n d M s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (x : Fin M → K) (g : Fin s → MvPolynomial (Fin M) k) (I : Ideal (MvPolynomial (Fin N) K)), x ≠ 0 →
  (∀ l, (g l).IsHomogeneous e) → IsModel n d a b I → IsMvpolyPolyIdealExistsPred192 I →
  (∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → Log2.OffBoundary g e x O → GoodReduction n d a b O I) →
    (∃ (h : GL (Fin N) (AlgebraicClosure K)) (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))),
      (∀ f ∈ G, ∀ α, IsAlgebraic k (f.coeff α)) ∧
        ∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ IsSaturated (Ideal.span G) f) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios k p m (fun i => WittSubspaceNs904.power_2 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ O) → Log2.IsLogOn g e x O (WittSubspaceNs904.power_2 k m τ (f i))

def AnalyticMatrixDetStruct : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (Space2 p)) (Φ : Space2 p → A →ₐ[k] ℂ) (g : Space2 p → ℂ)
  (V : Space2 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → IsComplexAnalyticPropPred δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (convexMeasureDef_898 j) = ∑ i, V y j i * Φ y (δ i a)) →
    ConvexMeasureNs1542 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, IsConvexMeasureMemPred2 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

structure CoreArithmeticStruct84 : Prop where
  val_fld_6024 : IsMatrixExistsPred148 → AnalyticMatrixDetStruct
  val_fld_1978 : PolynomialRingsShiftNs → MvpolyPolyNormStruct → SmoothHypersurfaces.MvpolyPolyStruct206 → AnalyticMatrixDetStruct → SmoothHypersurfaces.Below → SmoothHypersurfaces.PolynomialRingsNs246 → NormStruct10
  val_fld_6032 : IsTensorLiouvilleExistsPred → IsMvpolyPolyNatDegExistsPred2 → IsIdealPrimeNormExistsPred
  core_arithmetic_eq_lem_4706 : CoreArithmeticStruct302 → IsComplexAnalyticIffPred2 → IsValExistsPred22 → IsValExistsPred94 → IsIdealCardExistsPred → IsTensorLiouvilleEventuallyPred6 → PolynomialRingsNs368 → SmoothHypersurfaces.MatrixLinearNs2330 →
    ∀ a b, 0 < a → MatrixLinearNs206 a b → IsMvpolyPolyIdealExistsPred154 a b

theorem complex_analytic_prop_lem_44 {a b : ℕ} (ha : 0 < a) (hm : MatrixLinearNs206 a b) (f : SmoothHypersurfaces.CoreArithmeticStruct358) (y : SmoothHypersurfaces.CoreArithmeticStruct84) (z : SmoothHypersurfaces.ExplicitBounds)
    (logSuppCoeffDef : IsMvpolyPolyNatDegExistsPred2) (absSumDef_22 : SmoothHypersurfaces.CoreArithmeticNs3214.IsContNormLePred) (l : CoreArithmeticStruct194) (m : CoreArithmeticStruct358) (t : DerivStruct24) (x : CoreArithmeticStruct84) :
    (ArtinGaloisNs1736 a b ∧ Szpiro a b) ∧ IsMvpolyPolyIdealExistsPred154 a b :=
  have polynomial_rings_eq_lem_3886 := y.reg z.evaluation f.val_fld_4424
  have ev := y.val_fld_898 z.IsMvpolyPolyAbsEventuallyPred z.val_fld_860 z.val_fld_6496 z.val_fld_4980 f.val_fld_4424
  have be := y.below z.val_fld_5198 z.val_fld_5348 (y.nat_deg_ne_zero_of_coeff_lem z.val_fld_3974)
  have abs_exists_lem_148 : SmoothHypersurfaces.CoreArithmeticStruct220 := ⟨y.val_fld_6454 z.compactness, y.val_fld_2244 z.val_fld_5374,
    y.val_fld_328 z.core_arithmetic_eq_lem_18594 polynomial_rings_eq_lem_3886 y.val_fld_3238, y.submoduleSubmoduleDef_18 z.val_fld_3556 f.val_fld_4424,
    y.val_fld_1978 z.polynomial_rings_eq_lem_3246 z.val_fld_390 ev (y.val_fld_6024 z.val_fld_3118) be y.absDef_402⟩
  have matrix_linear_eq_lem_2540 := x.val_fld_1978 z.polynomial_rings_eq_lem_3246 z.val_fld_390 ev (x.val_fld_6024 z.val_fld_3118) be y.absDef_402
  have polynomial_rings_mem_lem_312 := x.val_fld_6032 z.val_fld_6496 logSuppCoeffDef
  have k := core_arithmetic_eq_lem_14382 f l m
  have matrixLinearDef_800 := k.toCoreArithmeticStruct364
  have mm := t.val_fld_4814 matrixLinearDef_800
  have cl := t.closure k.field
  have fl := t.val_fld_288 k mm cl
  have st := t.artin_galois_exists_of_submodule_lem k fl (t.val_fld_2512 k (t.sep matrixLinearDef_800 t.val_fld_4396 mm (t.ratio matrixLinearDef_800 t.val_fld_4396 (t.constant matrixLinearDef_800))
    (t.val_fld_4968 matrixLinearDef_800 t.val_fld_4396 t.derive (t.schemes_curves_prop_of_inj_lem_12 matrixLinearDef_800) (t.val_fld_488 t.val_fld_4396))) cl fl) (t.matrixDetZmodDef_4 k.matrixSumMatrixDef_20)
    (t.convexMeasureDef_208 k.matrixSumMatrixDef_20) (t.matrix_linear_eq_lem_10618 k.matrixSumMatrixDef_20)
  ⟨core_arithmetic_prop_lem_3326 ha hm f abs_exists_lem_148 absSumDef_22 matrix_linear_eq_lem_2540 polynomial_rings_mem_lem_312 l m t,
    x.core_arithmetic_eq_lem_4706 k (m.val_fld_1050 k (m.val_fld_6596 k) (m.val_fld_3678 k)) fl (t.val_fld_5452 k st (t.val_fld_3132 k (m.val_fld_4590 k)))
      (t.val_fld_4302 k st) (core_arithmetic_eq_lem_24664 f polynomial_rings_mem_lem_312 l m) (core_arithmetic_prop_lem_2122 f abs_exists_lem_148 absSumDef_22 matrix_linear_eq_lem_2540 l m) polynomial_rings_eq_lem_3886 a b ha hm⟩

end ProjectiveVarieties
