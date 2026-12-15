import Proofs.ArtinGalois.ConeConvexMeasureNs12
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3
import Proofs.ConvexMeasure.WittSubspaceNs138AbelianHeightsNs166

noncomputable section

open Set Module Arithmetic2.V.SchemeSetting

namespace Arithmetic2.MilnorWood.Cone
open MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef Dominates)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k K n) in
abbrev WittSubspaceSystemNs : Type := MatrixLinearNs52 k (![0, 1] : Fin (0 + 2) → K) n

def ConvexMeasureNs12.ArtinGaloisNs932 (P : ConvexMeasureNs12 K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len) : Prop :=
  (∀ i, P.w i (l i) ≠ 0 ∧ ∀ j, P.w i j / P.w i (l i) ∈ S) ∧ (P.w 4 (l 4) ∈ S ∨ (P.w 4 (l 4))⁻¹ ∈ S) ∧
    P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i ∈ S ∧ (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2)) ∈ S

def IsCoreArithmeticNeZeroPred26 (A : WittSubspaceSystemNs k K n) (c : ℕ) (ω : Fin A.N → K) : Prop :=
  ∀ b, ω b ≠ 0 ∧ ∀ b', (A.σ b / A.σ b') ^ c * (ω b / ω b') ∈ A.ring b'

def coreArithmeticDef_1754 (A : WittSubspaceSystemNs k K n) (a : Fin A.N → Fin n → ℕ) (b : Fin A.N) : K := A.convex_measure_eq_lem_7024 b / MatrixLinearNs72 (a b) (A.z b)

def IdealPrimeStruct58 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : ConvexMeasureNs12 K),
  Nonempty (ArtinGaloisNs80 k K) → HasTrdeg k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, Dominates k (P.w 2) (P.w 3 l)) →
  ∃ Y : ArtinGaloisNs80 k K, ∀ b, Algebra.FormallySmooth k (Y.artin_galois_eq_lem_7100 b) ∧ ∀ q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len), ProdSumProdStruct k ![0, 1] (IsIdealAbsPrimeExistsPred (Y.artin_galois_eq_lem_7100 b) q) z 0 ∧
      P.ArtinGaloisNs932 (IsIdealAbsPrimeExistsPred (Y.artin_galois_eq_lem_7100 b) q) z a l

def CoreArithmeticStruct274 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : ConvexMeasureNs12 K),
  Nonempty (ArtinGaloisNs80 k K) → HasTrdeg k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, Dominates k (P.w 2) (P.w 3 l)) →
    ∃ (A : WittSubspaceSystemNs k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
      ∀ b, P.ArtinGaloisNs932 (A.ring b) (A.z b) (a b) (l b)

def CoreArithmeticStruct202 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : ConvexMeasureNs12 K)
  (A : WittSubspaceSystemNs k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
  (∀ b, P.ArtinGaloisNs932 (A.ring b) (A.z b) (a b) (l b)) → ∃ c, A.IsPolynomialRingsExistsPred340 c ∧
    IsCoreArithmeticNeZeroPred26 A c (coreArithmeticDef_1754 A a) ∧ IsCoreArithmeticNeZeroPred26 A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)

def ValProdStruct : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (z : Fin n → K) (a : Fin n → ℕ)
  (D : Fin n → Derivation k K K) (O : ValuationSubring K), (∀ i, z i ∈ O ∧ z i ≠ 0) → ∃ u : Fin n → K,
    (1 ≤ O.valuation (∏ i, z i ^ a i) → ∀ i, O.valuation (u i) = 1) ∧
      O.valuation (matrixLinearDef_1496 D u) = O.valuation (matrix_linear_eq_lem_128 D z / MatrixLinearNs72 a z)

def IsCoreArithmeticEqPred496 : Prop := IsConvexMeasurePropPred4 fun {n _ _ _} _ U _ _ T c => ∀ Λ, U.ConvexMeasureAlgebraNs Λ → (∀ γ, (T γ).IdealSuppSchemeStruct Λ) →
  U.PolynomialRingsNs34 Λ (c * (n + 2))

def IsContExpProdLtPred : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (T : Fin N → ArtinGaloisNs88 X n)
  (θ κ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsMatrixLinearEqPred1430 → CoreArithmeticNs150 U T → ContinuousOn θ U.Ω → ContinuousOn κ U.Ω →
  (∀ γ, ((T γ).SchemesCurvesNs26 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).SchemesCurvesNs26 κ fun ζ => (T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a γ) ζ) →
    ∀ ε > (0 : ℝ), U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤

def IsContExistsPred16 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (φ φ' : X → ℝ),
  (∀ (T : ArtinGaloisNs88 X n) (l l' : Space2 n → ℂ) (e : ℤ), T.SchemesCurvesNs26 φ l → T.SchemesCurvesNs26 φ' l' →
    T.SchemesCurvesNs26 (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e) ∧
  (∀ (T : ArtinGaloisNs88 X n) (e : ℤ), T.IdealSuppSchemeStruct 0 ∧ (T.IdealSuppSchemeStruct φ → T.IdealSuppSchemeStruct φ' → T.IdealSuppSchemeStruct (φ + (e : ℝ) • φ'))) ∧
  (∀ (N : ℕ) (T : Fin N → ArtinGaloisNs88 X n), U.IsMatrixLinearEqPred1430 → CoreArithmeticNs150 U T → ContinuousOn φ U.Ω → ContinuousOn φ' U.Ω →
    (∀ γ, ∃ l, (T γ).SchemesCurvesNs26 φ l ∧ (T γ).SchemesCurvesNs26 φ' l) → U.Le φ φ') ∧
  (U.Le φ φ' → U.core_arithmetic_eq_lem_244 φ ⊆ U.core_arithmetic_eq_lem_244 φ' ∧ (U.EffectiveForm φ → U.EffectiveForm φ') ∧
    (U.Le φ' φ → ∀ A : TowerConstants X, A.MatrixLinearStruct6 U φ → A.MatrixLinearStruct6 U φ'))

def IsCoreArithmeticEqPred612 : Prop := ∀ (n e a b : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (φ φ' B : X → ℝ), U.IsMatrixLinearEqPred1430 →
  (∀ ε > (0 : ℝ), U.EffectiveForm (φ + ε • U.α)) → (∀ ε > (0 : ℝ), U.EffectiveForm (φ' + ε • U.α)) → U.Le 0 B →
    U.EffectiveForm ((e : ℝ) • B - U.α) → U.EffectiveForm ((a : ℝ) • φ + (b : ℝ) • φ' + B)

def IsContLogExistsPred : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (y : Fin r → X → ℂ)
  (b : Fin n → Fin r) (Λ : X → ℝ), U.IsMatrixLinearEqPred1430 → (∀ i, U.MatrixLinearNs1264 (y i)) → U.Indep (y ∘ b) 1 → ContinuousOn Λ U.Ω →
    U.EffectiveForm Λ → ∃ g ∈ U.matrix_linear_eventually_lem_2 (Λ + (n + 1 : ℝ) • fun x => Real.log (1 + cont_measurable_norm_eq_lem y x)), g ≠ 0

def IsCoreArithmeticSubsetPred : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n) (A : TowerConstants X) (κ Λ : X → ℝ),
  U.IsMvpolyPolyAbsNeZeroPred2 → A.IsMatrixLinearEqZeroPred38 U κ Λ → U.matrix_linear_eventually_lem_2 Λ ⊆ U.core_arithmetic_eq_lem_244 (κ + Λ)

variable [Algebra k ℂ]

def logDef (A : WittSubspaceSystemNs k K n) {R : Subalgebra k K} (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n) (c : ℕ) (ω : Fin A.N → K) (φ : PolynomialRingsNs1702 R) : ℝ :=
  Real.log (matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * ω b)) - c * U.α φ

def ConvexMeasureNs12.matrix_linear_mem_of_mvpoly_poly_lem_134 (P : ConvexMeasureNs12 K) {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) : ℝ := Real.log (1 + matrixNormSumDef (φ.suppCoeffDef (P.w 4)))

def DiffOnDiffStruct : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (A : WittSubspaceSystemNs k K n)
  (R : Subalgebra k K) (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n), A.IsPolynomialRingsExistsPred340 c → A.MatrixLinearNs364 R → PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D →
  (∀ ω, IsCoreArithmeticNeZeroPred26 A c ω → (∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) → U.MatrixLinearNs220 (logDef A U c ω + (c : ℝ) • U.α) ∧
    ∀ b T, A.IsDisc b T → T.ConvexMeasureNs1992 U → T.SchemesCurvesNs26 (logDef A U c ω) (PolynomialRingsNs1702.val (ω b) ∘ T.ι)) ∧
  ∀ b T, A.IsDisc b T → T.ConvexMeasureNs1992 U → (∀ s ∈ R, DifferentiableOn ℂ (PolynomialRingsNs1702.val s ∘ T.ι) T.matrix_linear_prop_of_mvpoly_poly_lem_2) ∧
    ∀ (r : ℕ) (w : Fin r → K) (s : K), s ≠ 0 → s ∈ R → s⁻¹ ∈ R → (∀ j, w j / s ∈ A.ring b) → (∃ j, s / w j ∈ A.ring b ∧
      w j ≠ 0) → T.SchemesCurvesNs26 (fun φ => Real.log (matrixNormSumDef (φ.suppCoeffDef w))) (PolynomialRingsNs1702.val s ∘ T.ι)

def IsCoreArithmeticPropPred78 (Q : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {R : Subalgebra k K}
    (A : WittSubspaceSystemNs k K n), ConvexMeasureNs12 K → (Fin A.N → Fin n → ℕ) → MatrixLinearNs626 (PolynomialRingsNs1702 R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (P : ConvexMeasureNs12 K) (A : WittSubspaceSystemNs k K n)
    (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len) (R : Subalgebra k K) (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n), (∀ b, P.ArtinGaloisNs932 (A.ring b) (A.z b) (a b) (l b)) →
    A.IsPolynomialRingsExistsPred340 c → IsCoreArithmeticNeZeroPred26 A c (coreArithmeticDef_1754 A a) → (IsCoreArithmeticNeZeroPred26 A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)) → A.MatrixLinearNs364 R →
    (∀ i j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R) → PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D → 0 < P.m → Q A P a U c

def IsProdExistsPred22 : Prop := IsCoreArithmeticPropPred78 fun A P a U c => (∀ i, U.MatrixLinearNs220 (P.ncard_supp_eq_zero_of_lin_indep_lem i)) ∧ U.MatrixLinearNs220 P.matrix_linear_mem_of_mvpoly_poly_lem_134 ∧
  ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → ArtinGaloisNs88 _ _) (inf_place_fld_8 ψ : _ → ℝ) (σ : _) (a₀ : _),
    U.IsContInjEqZeroPred (PolynomialRingsNs1702.suppCoeffDef ![0, 1]) ∧ IsAbsExistsPred288 U (PolynomialRingsNs1702.suppCoeffDef ![0, 1]) inf_place_fld_8 T σ a₀ c ∧ U.Le ψ P.ψ ∧ U.Le P.ψ ψ ∧ U.Le 0 P.θ ∧
    U.MatrixLinearNs220 ((P.m : ℝ) • ψ + (c : ℝ) • U.α) ∧ U.MatrixLinearNs220 (logDef A U c (coreArithmeticDef_1754 A a) + (c : ℝ) • U.α) ∧ ∀ γ,
      ((T γ).SchemesCurvesNs26 P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹) ∧
      ((T γ).SchemesCurvesNs26 (logDef A U c (coreArithmeticDef_1754 A a)) fun ζ => (T γ).J ((T γ).ι ζ) / MatrixLinearNs72 (a (b γ)) ζ) ∧
      (T γ).IdealSuppSchemeStruct U.α ∧ (T γ).IdealSuppSchemeStruct ((P.m : ℝ) • ψ) ∧ (T γ).IdealSuppSchemeStruct (logDef A U c (coreArithmeticDef_1754 A a)) ∧
      (T γ).IdealSuppSchemeStruct P.matrix_linear_mem_of_mvpoly_poly_lem_134 ∧ ∀ i, (T γ).IdealSuppSchemeStruct (P.ncard_supp_eq_zero_of_lin_indep_lem i)

def target (A : WittSubspaceSystemNs k K n) (P : ConvexMeasureNs12 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K} (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n)
    (c M j e r : ℕ) : PolynomialRingsNs1702 R → ℝ :=
  (M : ℝ) • logDef A U c (coreArithmeticDef_1754 A a) - (j : ℝ) • (P.ncard_supp_eq_zero_of_lin_indep_lem 0 - P.ncard_supp_eq_zero_of_lin_indep_lem 1) - (e : ℝ) • P.ncard_supp_eq_zero_of_lin_indep_lem 4 + (r : ℝ) • P.matrix_linear_mem_of_mvpoly_poly_lem_134

def IsPolynomialRingsLePred50 : Prop := IsCoreArithmeticPropPred78 fun {_ _} _ _ _ _ {n _} A P a U c => ∀ B : TowerConstants _, 0 < n → B.MatrixLinearStruct6 U P.ψ →
  B.IsCoreArithmeticIffPred86 U P.θ → U.ArtinGaloisNs68 P.θ → (∀ ε > (0 : ℝ), U.EffectiveForm (logDef A U c (coreArithmeticDef_1754 A a) - P.ψ + ε • U.α)) ∧ ∀ M j e r,
    ContinuousOn (target A P a U c M j e r) U.Ω ∧
      U.matrix_linear_eventually_lem_2 (target A P a U c M j e r) ⊆ U.core_arithmetic_eq_lem_244 (target A P a U c (M + 1) j e r)

def IsValExistsPred102 : Prop := IsCoreArithmeticPropPred78 fun {_ K} _ _ _ _ {_ _} A P a U c => ∀ M j e r,
  (∃ h ∈ U.core_arithmetic_eq_lem_244 (target A P a U c M j e r), h ≠ 0) → ∃ f ≠ (0 : K), ∀ (O : ValuationSubring K) b,
    (∀ x ∈ A.ring b, x ∈ O) → ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l',
      O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤ O.valuation (P.w 1 l') ^ j * B ^ r * O.valuation (coreArithmeticDef_1754 A a b) ^ M

structure PolynomialRingsStruct232 : Prop where
  witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134
  point : IsNormExistsPred66
  val_fld_3556 : Hyperbolic.Log2.PolynomialRingsNs2212
  mvpoly_poly_exists_lem_94 : Hyperbolic.PolynomialRingsShiftNs
  deriv_sum_eq_of_coeff_lem : IsSumExistsPred128
  away : PolynomialRingsStruct190
  MatrixLinearNs2798 : IdealPrimeStruct48
  val_fld_6632 : IdealPrimeStruct20
  two : InjStruct28
  glue : ArtinGaloisNs760
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear
  core_arithmetic_eq_lem_5708 : PolynomialRingsStruct260
  projection : PolynomialRingsNs82
  primeDef_50 : IsPolynomialRingsExistsPred254
  val_fld_4936 : IsPolynomialRingsEqPred1566
  common : IsAbsExistsPred272
  deriv_sum_eq_of_analytic_lem : IsContExpNormExistsPred2
  cover : IsContNormIntegralLtPred
  integral : IsNormProdIntegralLtPred
  limit : IsContExpNormExistsPred
  level : ArtinGaloisNs1702
  bound : IsCoreArithmeticEqPred1630
  val_fld_6756 : IsCoreArithmeticEqPred1514
  IsAbsExistsPred328 : WittSubspaceNs138.IsProdEqPred4
  combinatoricsGraphDef_72 : WittSubspaceNs138.IsContProdEqPred
  positive : IsConvexMeasureEqPred208

def IsCoreArithmeticEqPred2412 : Prop := PolynomialRingsStruct232 → IdealPrimeStruct58
def IsCoreArithmeticEqPred2238 : Prop := PolynomialRingsStruct232 → IdealPrimeStruct58 → CoreArithmeticStruct274
def IsCoreArithmeticEqPred1700 : Prop := PolynomialRingsStruct232 → CoreArithmeticStruct202
def IsCoreArithmeticEqPred2676 : Prop := PolynomialRingsStruct232 → IsContExistsPred16
def IsCoreArithmeticEqPred1698 : Prop := PolynomialRingsStruct232 → IsContExistsPred16 → IsCoreArithmeticEqPred496
def IsCoreArithmeticEqPred3032 : Prop := PolynomialRingsStruct232 → IsContExpProdLtPred
def IsCoreArithmeticEqPred2790 : Prop := PolynomialRingsStruct232 → IsCoreArithmeticEqPred612
def IsCoreArithmeticEqPred1980 : Prop := PolynomialRingsStruct232 → IsContLogExistsPred
def IsCoreArithmeticEqPred1306 : Prop := PolynomialRingsStruct232 → IsCoreArithmeticSubsetPred
def IsCoreArithmeticEqPred1120 : Prop := PolynomialRingsStruct232 → DiffOnDiffStruct
def IsCoreArithmeticEqPred240 : Prop := PolynomialRingsStruct232 → IsContExistsPred16 → DiffOnDiffStruct → IsProdExistsPred22
def IsCoreArithmeticEqPred674 : Prop := PolynomialRingsStruct232 → IsContExistsPred16 → IsCoreArithmeticEqPred496 → IsContExpProdLtPred → IsCoreArithmeticSubsetPred → IsProdExistsPred22 → IsPolynomialRingsLePred50
def IsCoreArithmeticEqPred910 : Prop := PolynomialRingsStruct232 → IsProdExistsPred22 → IsValExistsPred102
def IsCoreArithmeticEqPred2438 : Prop := PolynomialRingsStruct232 → CoreArithmeticStruct274 → CoreArithmeticStruct202 → ValProdStruct → IsCoreArithmeticEqPred612 → IsContLogExistsPred → IsPolynomialRingsLePred50 →
  IsValExistsPred102 → ValStruct64
def IsCoreArithmeticEqPred196 : Prop := ValStruct64 → IsArtinGaloisEqPred1878

theorem core_arithmetic_prop_lem_1184 (loc : IsCoreArithmeticEqPred2412) (atlas : IsCoreArithmeticEqPred2238) (cocycles : IsCoreArithmeticEqPred1700) (frame : ValProdStruct)
    (principal : IsCoreArithmeticEqPred2676) (exact : IsCoreArithmeticEqPred1698) (finite : IsCoreArithmeticEqPred3032) (sum : IsCoreArithmeticEqPred2790)
    (adjoint : IsCoreArithmeticEqPred1980) (base : IsCoreArithmeticEqPred1306) (weights : IsCoreArithmeticEqPred1120) (primeDef_50 : IsCoreArithmeticEqPred240)
    (polynomial_rings_prop_of_finrank_lem : IsCoreArithmeticEqPred674) (form : IsCoreArithmeticEqPred910) (forms : IsCoreArithmeticEqPred2438) (h : PolynomialRingsStruct232) : ValStruct64 :=
  have hd := primeDef_50 h (principal h) (weights h)
  forms h (atlas h (loc h)) (cocycles h) frame (sum h) (adjoint h)
    (polynomial_rings_prop_of_finrank_lem h (principal h) (exact h (principal h)) (finite h) (base h) hd) (form h hd)

end Arithmetic2.MilnorWood.Cone
