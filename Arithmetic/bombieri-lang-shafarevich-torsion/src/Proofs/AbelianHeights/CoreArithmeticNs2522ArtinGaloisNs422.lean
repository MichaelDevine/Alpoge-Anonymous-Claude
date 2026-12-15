import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsExists
import Proofs.SchemesCurves.CoreArithmeticNs2522WittSubspaceNs1084
import Proofs.SchemesCurves.CoreArithmeticNs2522MatrixLinearNs726

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K SchemesCurvesGaloisNs4 AlgebraicGeometry Matrix Height Module NumberField

structure ArtinGaloisNs422 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (g k N m : ℕ) where
  artin_galois_eq_lem_7100 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, artin_galois_eq_lem_7100)
  exp : (Fin g → ℂ) →+ ArtinGaloisNs1088 A σ
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  artin_galois_iff_of_mvpoly_poly_lem_72 : WittSubspaceNs1084 A.X (Fin m)
  form : Fin m → V (Fin g) → ℂ
  dim_eq : dim A = g
  val_fld_6328 : SchemesCurvesStruct78 parameter exp
  absDef_314 : MatrixLinearNs1282 Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  kernel : ∀ v, exp (linear *ᵥ v) = 0 → v ∈ matrixMatrixDef_12 Ω
  exponent : ∀ v ∈ matrixMatrixDef_12 Ω, k • exp (linear *ᵥ v) = 0
  coreArithmeticDef_1122 : ∀ l, ComplexAnalyticNs154 Ω (N ^ 2 : ℕ) (form l)
  periodic : ∀ l x, exp (linear *ᵥ convex_measure_exists_lem_240 Ω x) = 0 → mvpoly_poly_eq_lem_4 (N ^ 2 : ℕ) x (form l) = form l
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ b, (fun x => core_arithmetic_nonempty_lem N Ω ((N : ℝ) • x) b) ∈ Submodule.span ℂ (Set.range form)
  mvpolyPolyDef_1202 : ∀ x, artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 (exp (linear *ᵥ convex_measure_exists_lem_240 Ω x)).artinGaloisDef_16 (form · x)

def IsLogHeightEventuallyPred {K ι : Type} [Field K] [NumberField K] (z : ℕ → ι → K) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (z j) ≤ (η + ε) * j ^ 2

def ArtinGaloisNs1912 (g k N d c : ℕ) (p : ℤ → Prop) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) σ m
  (X : ArtinGaloisNs422 A σ g k N m) (P : ArtinGaloisNs1088 A (RingHom.id K)) (z : ℕ → Fin m → K) (η : ℝ), finrank ℚ K ≤ d →
  p (discr K) → IsAbelianHeightsExistsPred38 P → (∀ j, X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 (j • P).artinGaloisDef_16 (z j)) → IsLogHeightEventuallyPred z η →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 N X.Ω) ∧ finrank ℚ L ≤ c ∧ 1 + logHeight y ≤ c * η

def IsAbelianHeightsNeZeroPred36 (g N : ℕ) : Prop := g ≠ 0 ∧ 2 * coreArithmeticDef_1530 g ≤ N ∧ 16 ∣ N

def IsComputableExistsPred170 : Prop :=
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ g k N n, IsAbelianHeightsNeZeroPred36 g N → ∃ c, ArtinGaloisNs1912 g k N n c (·.natAbs ≤ n)) ∧
  (WittSubspaceNs424.IsComputableExistsPred134 → ∃ c : ℕ → ℕ, Computable c ∧ ∀ g k N n, g + k + N ≤ n → IsAbelianHeightsNeZeroPred36 g N →
    ArtinGaloisNs1912 g k N n (c n) (·.natAbs ≤ n)) ∧
  (WittSubspaceNs424.PolynomialRingsNs1034 → ∀ g k N d, IsAbelianHeightsNeZeroPred36 g N → ∃ c, ArtinGaloisNs1912 g k N d c fun _ => True)

def IsAbelianHeightsExistsPred62 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (e : AlgebraicNumbers →+* ℂ) g (F : SchemesCurvesNs684 A e g) χ E
  k N, MatrixLinearNs316 χ → MatrixLinearNs780 F.complex E k → k ≠ 0 → (∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) → N ≠ 0 →
  16 ∣ N → ∃ m, Nonempty (ArtinGaloisNs422 A (e.comp (algebraMap K AlgebraicNumbers)) g k N m)

def IsAbelianHeightsExistsPred4 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) σ g k N m (X : ArtinGaloisNs422 A σ g k N m)
  (P : ArtinGaloisNs1088 A (RingHom.id K)), N ≠ 0 → 16 ∣ N → IsAbelianHeightsExistsPred38 P →
  ∃ z : ℕ → Fin m → K, (∀ j, X.artin_galois_iff_of_mvpoly_poly_lem_72.SchemesCurvesNs414 (j • P).artinGaloisDef_16 (z j)) ∧ ∃ η, IsLogHeightEventuallyPred z η

def IsAbelianHeightsExistsPred280 : Prop := ∀ N, N ≠ 0 → 16 ∣ N → ∃ (K : AlgClosureLoc10) (_ : NumberField K) (A : SchemesCurvesNs602 K) (σ : _) (m : ℕ)
  (_ : ArtinGaloisNs422 A σ 1 1 N m) (P : ArtinGaloisNs1088 A (RingHom.id K)), IsAbelianHeightsExistsPred38 P

end CoreArithmeticNs2522
