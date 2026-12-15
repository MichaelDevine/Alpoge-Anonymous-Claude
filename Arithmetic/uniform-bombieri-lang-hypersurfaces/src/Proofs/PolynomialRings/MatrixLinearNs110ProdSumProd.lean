import Proofs.ArtinGalois.MilnorWoodMatrixLinear1496
import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq
import Proofs.SchemesCurves.Log2OffBoundary

noncomputable section

open Metric Set Topology Module Arithmetic2.V.SchemeSetting

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef convexMeasureDef_898 Dominates CombinatoricsGraphNs30 PolynomialRingsNs1774 mvpolyPolyDef_778 abelianHeightsDef_36 mvpolyPolyMvpolyDef_172)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

variable (k) in
structure ProdSumProdStruct (y : Fin d → K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) : Prop where
  mem : ∀ i, z i ∈ S ∧ z i ≠ 0
  span : ∀ w ∈ S, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
    KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)
  coprime : ∀ i, ∀ w ∈ S, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ S → w / z i ∈ S
  monomial : ∃ l, y l ≠ 0 ∧ (∀ j, y j / y l ∈ S) ∧ abelian_heights_eq_lem_3072 (fun j => y j / y l) / ∏ i, z i ^ a i ∈ S ∧
    (∏ i, z i ^ a i) / abelian_heights_eq_lem_3072 (fun j => y j / y l) ∈ S

def IsChart (y : Fin d → K) (A : Subalgebra k K) (z : Fin n → K) (a : Fin n → ℕ) : Prop :=
  Algebra.FormallySmooth k A ∧ ProdSumProdStruct k y A z a

def matrixLinearDef_4 (A : Subalgebra k K) (s : K) : Subalgebra k K := Algebra.adjoin k (insert s⁻¹ A)

variable (k) in
def polynomial_rings_eq_lem_4130 {M : ℕ} (w : Fin M → K) (s : K) : Subalgebra k K := Algebra.adjoin k (range fun i => w i / s)

def matrix_linear_eq_lem_128 (D : Fin n → Derivation k K K) (z : Fin n → K) : K := (Matrix.of fun i j => D j (z i)).det

variable (k) in
structure MatrixLinearNs52 (y : Fin d → K) (n : ℕ) where
  M : ℕ
  N : ℕ
  w : Fin M → K
  o : Fin (n + 1) → Fin M
  s : Fin N → Fin M
  z : Fin N → Fin n → K
  a : Fin N → Fin n → ℕ
  D : Basis (Fin n) K (Derivation k K K)
  one : w (o 0) = 1
  basis : IsTranscendenceBasis k fun i : Fin n => w (o i.succ)
  dual : ∀ i j, D j (w (o i.succ)) = if i = j then 1 else 0
  ne : ∀ b, w (s b) ≠ 0
  top : IntermediateField.adjoin k (range w) = ⊤
  dom : ∀ i, Dominates k (w ∘ o) (w i) ∧ Dominates k (w ∘ s) (w i)
  artin_galois_eq_lem_7100 : ∀ b, IsChart y (polynomial_rings_eq_lem_4130 k w (w (s b))) (z b) (a b)

namespace MatrixLinearNs52
variable {y : Fin d → K} (A : MatrixLinearNs52 k y n)

def polynomialRingsDef_44 (i : Fin n) : K := A.w (A.o i.succ)
def σ (b : Fin A.N) : K := A.w (A.s b)
def ring (b : Fin A.N) : Subalgebra k K := polynomial_rings_eq_lem_4130 k A.w (A.σ b)
def convex_measure_eq_lem_7024 (b : Fin A.N) : K := matrix_linear_eq_lem_128 A.D (A.z b)
def coreArithmeticDef_1754 (b : Fin A.N) : K := A.convex_measure_eq_lem_7024 b / MatrixLinearNs72 (A.a b) (A.z b)

def IsPolynomialRingsExistsPred340 (c : ℕ) : Prop := (∀ O : ValuationSubring K, (∀ x : k, algebraMap k K x ∈ O) → ∃ b, ∀ x ∈ A.ring b, x ∈ O) ∧
  ∀ b, A.convex_measure_eq_lem_7024 b ≠ 0 ∧ IsTranscendenceBasis k (A.z b) ∧ IsFractionRing (A.ring b) K ∧ ∀ b',
    (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧ (A.σ b / A.σ b') ^ c * (A.convex_measure_eq_lem_7024 b' / A.convex_measure_eq_lem_7024 b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.coreArithmeticDef_1754 b / A.coreArithmeticDef_1754 b') ∈ A.ring b'

def MatrixLinearNs364 (R : Subalgebra k K) : Prop := (∀ i, A.w i ∈ R) ∧ (∀ i, y i ∈ R ∧ ∀ j, (y i - y j)⁻¹ ∈ R) ∧
  ∀ b, (A.σ b)⁻¹ ∈ R ∧ A.convex_measure_eq_lem_7024 b ∈ R ∧ (A.convex_measure_eq_lem_7024 b)⁻¹ ∈ R ∧ ∀ i, (A.z b i)⁻¹ ∈ R

end MatrixLinearNs52

def IsSumExistsPred128 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ),
  (∀ ξ : Fin n → K, IsTranscendenceBasis k ξ →
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧
  ∀ D : Basis (Fin n) K (Derivation k K K),
    (∀ (d : ℕ) (y : Fin d → K), Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
      ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b)) ∧
    (HasTrdeg k K n → ∀ z : Fin n → K, IsTranscendenceBasis k z ↔ matrix_linear_eq_lem_128 D z ≠ 0) ∧
    ∀ D' : Basis (Fin n) K (Derivation k K K), ∃ c ≠ (0 : K), ∀ u, matrixLinearDef_1496 D' u = c * matrixLinearDef_1496 D u

def IdealPrimeInjStruct : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (ArtinGaloisNs80 k K) → HasTrdeg k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ Y : ArtinGaloisNs80 k K, ∀ b,
    Algebra.FormallySmooth k (Y.artin_galois_eq_lem_7100 b) ∧ ∀ q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b), q.asIdeal.IsMaximal →
      ∃ (z : Fin n → K) (a : Fin n → ℕ), ProdSumProdStruct k y (IsIdealAbsPrimeExistsPred (Y.artin_galois_eq_lem_7100 b) q) z a

def PolynomialRingsStruct190 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K), ∀ s ∈ A, s ≠ 0 →
  (∀ x, x ∈ matrixLinearDef_4 A s ↔ ∃ e : ℕ, s ^ e * x ∈ A) ∧ (Algebra.FormallySmooth k A → Algebra.FormallySmooth k (matrixLinearDef_4 A s)) ∧
    ∀ (n d : ℕ) (y : Fin d → K) (z : Fin n → K) (a : Fin n → ℕ), ProdSumProdStruct k y A z a → ProdSumProdStruct k y (matrixLinearDef_4 A s) z a

def IdealPrimeStruct48 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K) (A : Subalgebra k K)
  (q : PrimeSpectrum A) (z : Fin n → K) (a : Fin n → ℕ), A.FG → ProdSumProdStruct k y (IsIdealAbsPrimeExistsPred A q) z a →
    ∃ s : A, s ∉ q.asIdeal ∧ ProdSumProdStruct k y (matrixLinearDef_4 A s) z a

def IdealPrimeStruct20 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K) (P : Subalgebra k K → Prop),
  (∀ b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), q.asIdeal.IsMaximal → ∃ s : Y.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal ∧ P (matrixLinearDef_4 (Y.artin_galois_eq_lem_7100 b) s)) →
  ∃ (M N : ℕ) (w : Fin (M + 1) → K) (s : Fin N → Fin (M + 1)), w 0 = 1 ∧ IntermediateField.adjoin k (range w) = ⊤ ∧
    (∀ i, Dominates k (w ∘ s) (w i)) ∧ ∀ b, w (s b) ≠ 0 ∧ P (polynomial_rings_eq_lem_4130 k w (w (s b)))

def PolynomialRingsStruct268 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (ArtinGaloisNs80 k K) → HasTrdeg k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → Nonempty (MatrixLinearNs52 k y n)

def InjStruct28 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (D : Basis (Fin n) K (Derivation k K K)) (z z' : Fin n → K)
  (a a' : Fin n → ℕ), Function.Injective y → ProdSumProdStruct k y A z a → ProdSumProdStruct k y A z' a' →
    matrix_linear_eq_lem_128 D z ≠ 0 ∧ matrix_linear_eq_lem_128 D z' / matrix_linear_eq_lem_128 D z ∈ A ∧ matrix_linear_eq_lem_128 D z' / MatrixLinearNs72 a' z' / (matrix_linear_eq_lem_128 D z / MatrixLinearNs72 a z) ∈ A

def ArtinGaloisNs760 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : MatrixLinearNs52 k y n), Function.Injective y → ∃ c, A.IsPolynomialRingsExistsPred340 c

def WittSubspaceNs72 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n M : ℕ) (A : Subalgebra k K)
  [IsFractionRing A K] (z : Fin n → K) (x : Fin M → K), Algebra.adjoin k (range (Sum.elim z x)) = A →
  Algebra.FormallySmooth k A → IsTranscendenceBasis k z → (∀ j, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
    KaehlerDifferential.D k K (x j) = ∑ i, c i • KaehlerDifferential.D k K (z i)) →
  ∃ (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (g : MvPolynomial (Fin n ⊕ Fin M) k),
    (∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0) ∧
    MvPolynomial.aeval (Sum.elim z x) g = 1 ∧
      ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f)

def ContainsSpecialLinear : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d r : ℕ) (y : Fin (d + 2) → K) (x : Fin r → K),
  y 1 = 1 → Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
    ∃ (s : K) (e : ℕ), s ≠ 0 ∧ ∀ i, Dominates k (fun a => y a ^ e) (s * x i)

def ConvexMeasureNs2250 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K) (S : Set K)
  (z : Fin n → K) (a : Fin n → ℕ) (D : Fin n → Derivation k K K) (O : ValuationSubring K), y 0 = 0 → ProdSumProdStruct k y S z a →
  (∀ x ∈ S, x ∈ O) → ∃ u : Fin n → K, ((∀ i j, i ≠ j → O.valuation (y i - y j) = 1) → ∀ i, O.valuation (u i) = 1) ∧
    O.valuation (matrixLinearDef_1496 D u) = O.valuation (matrix_linear_eq_lem_128 D z / MatrixLinearNs72 a z)

variable [Algebra k ℂ]

def PolynomialRingsNs1702 (R : Subalgebra k K) : Type := R →ₐ[k] ℂ

open Classical in
def PolynomialRingsNs1702.val {R : Subalgebra k K} (s : K) (φ : PolynomialRingsNs1702 R) : ℂ := if h : s ∈ R then (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ else 0

instance (R : Subalgebra k K) : TopologicalSpace (PolynomialRingsNs1702 R) := .induced (fun φ s => φ.val s) Pi.topologicalSpace

def PolynomialRingsNs1702.suppCoeffDef {R : Subalgebra k K} {ι : Type} (s : ι → K) (φ : PolynomialRingsNs1702 R) (i : ι) : ℂ := φ.val (s i)

def mvpolyPolyMvpolyDef_406 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) : Subalgebra k K :=
  Algebra.adjoin k (insert t (insert (MvPolynomial.aeval ξ Δ)⁻¹ (range ξ)))

def mvpolyPolyDef_870 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Ω : Set (PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ))) :
    MatrixLinearNs626 (PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) n := ⟨Ω, PolynomialRingsNs1702.suppCoeffDef ξ, MvPolynomial.map (algebraMap k ℂ) Δ⟩

section
variable {R : Subalgebra k K} (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n)

def IsDerivMemPred (D : Fin n → Derivation k K K) : Prop := ∀ s ∈ R, ∀ j, D j s ∈ R ∧ ∀ O τ, U.IsDiffOnDiffMemPred O τ → ∀ ζ ∈ O,
  fderiv ℂ (PolynomialRingsNs1702.val s ∘ τ) ζ (convexMeasureDef_898 j) = (τ ζ).val (D j s)

variable (R) in
def CoreArithmeticNs190 : Prop := ∀ (ι : Type) [Fintype ι] (g : ι → K) (f : K), (∀ i, g i ∈ R) → f ∈ R → Dominates k g f →
  ∃ B : ℝ, ∀ φ : PolynomialRingsNs1702 R, ‖φ.val f‖ ^ 2 ≤ B * matrixNormSumDef (φ.suppCoeffDef g)

def ArtinGaloisNs2940 : Prop := ∀ h, U.MatrixLinearNs1264 h → (∃ φ ∈ U.Ω, h φ ≠ 0) → ∃ f ≠ (0 : K), ∀ (ι : Type) [Fintype ι] [Nonempty ι]
  (g : ι → K) (s : K) (B : ℝ), (∀ i, g i ∈ R) → s ∈ R → (∀ φ ∈ U.Ω, ‖h φ * φ.val s‖ ^ 2 ≤ B * matrixNormSumDef (φ.suppCoeffDef g)) →
    Dominates k g (f * s)

structure PolynomialRingsStruct86 (ξ : Fin n → K) (D : Fin n → Derivation k K K) : Prop where
  fg : R.FG
  core_arithmetic_prop_lem_162 : U.IsMatrixLinearEqPred1430
  combinatorics_graph_ne_zero_of_cont_card_lem : IsClopen U.Ω
  proj : U.p = PolynomialRingsNs1702.suppCoeffDef ξ
  matrix_linear_prop_of_norm_lem_16 : ∀ s ∈ R, U.MatrixLinearNs1264 (PolynomialRingsNs1702.val s)
  val_fld_1528 : IsDerivMemPred U D
  polynomial_rings_prop_of_finrank_lem : CoreArithmeticNs190 R
  core_arithmetic_eq_lem_21702 : ArtinGaloisNs2940 U

def MatrixLinearNs52.mvpolyPolyIdealDef {y : Fin d → K} (A : MatrixLinearNs52 k y n) (c : ℕ) (φ : PolynomialRingsNs1702 R) : ℝ :=
  Real.log (matrixNormSumDef (φ.suppCoeffDef fun b => A.σ b ^ c * A.coreArithmeticDef_1754 b)) - c * U.α φ

def MatrixLinearNs52.IsDisc {y : Fin d → K} (A : MatrixLinearNs52 k y n) (b : Fin A.N) (T : ArtinGaloisNs88 (PolynomialRingsNs1702 R) n) : Prop :=
  (∀ φ ∈ T.V.Ω, T.V.p φ = φ.suppCoeffDef (A.z b) ∧ T.J φ = φ.val (A.convex_measure_eq_lem_7024 b)) ∧ ∃ Φ : Space2 n → PolynomialRingsNs1702 (A.ring b),
    ContinuousOn Φ (closedBall T.c (2 * T.r)) ∧ (∀ ζ ∈ closedBall T.c (2 * T.r), (Φ ζ).suppCoeffDef (A.z b) = ζ) ∧
      ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ s ∈ A.ring b, (T.ι ζ).val s = (Φ ζ).val s

end

def IsTensorLiouvilleEqPred48 (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ},
    (Fin n → K) → K → MvPolynomial (Fin n) k → CombinatoricsGraphNs30 n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K) (t : K)
    (Δ : MvPolynomial (Fin n) k) (Z : CombinatoricsGraphNs30 n), PolynomialRingsNs1774 ξ t Δ Z → P ξ t Δ Z

def IsNormExistsPred2 : Prop := IsTensorLiouvilleEqPred48 fun {k _} _ _ _ _ {n} ξ t Δ Z =>
  IsEmbedding (fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => (φ.suppCoeffDef ξ, φ.val t)) ∧
  range (fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => (φ.suppCoeffDef ξ, φ.val t)) = Z.matrix_linear_nonempty_lem_12 ∧ MvPolynomial.aeval ξ Δ ≠ 0 ∧
  (∀ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_778 ξ t S ∈ mvpolyPolyMvpolyDef_406 ξ t Δ ∧
    ∀ φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ), φ.val (mvpolyPolyDef_778 ξ t S) = abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) (φ.suppCoeffDef ξ, φ.val t)) ∧
  ∀ s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ, ∀ᶠ e : ℕ in Filter.atTop,
    ∃ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_778 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s

def IsPolynomialRingsMemPred30 : Prop := IsTensorLiouvilleEqPred48 fun ξ t Δ _ => (mvpolyPolyDef_870 ξ t Δ univ).IsMvpolyPolyAbsNeZeroPred2 ∧
  Nonempty (PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) ∧ ∀ s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ, (mvpolyPolyDef_870 ξ t Δ univ).MatrixLinearNs1264 (PolynomialRingsNs1702.val s)

def IsPolynomialRingsEqPred326 : Prop := IsTensorLiouvilleEqPred48 fun {k K} _ _ _ _ {n} ξ t Δ _ => ∀ D : Fin n → Derivation k K K,
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) → IsDerivMemPred (mvpolyPolyDef_870 ξ t Δ univ) D

def IsPolynomialRingsEqPred928 : Prop := IsTensorLiouvilleEqPred48 fun ξ t Δ _ => CoreArithmeticNs190 (mvpolyPolyMvpolyDef_406 ξ t Δ)

def IsCoeffExistsPred22 : Prop := IsTensorLiouvilleEqPred48 fun ξ t Δ _ => ∀ Ω, IsClopen Ω → ArtinGaloisNs2940 (mvpolyPolyDef_870 ξ t Δ Ω)

def PolynomialRingsStruct260 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (D : Fin n → Derivation k K K) (u : ι → K), Nonempty (ArtinGaloisNs80 k K) → IsTranscendenceBasis k ξ →
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) →
    ∃ (R : Subalgebra k K) (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n), PolynomialRingsStruct86 U ξ D ∧ ∀ i, u i ∈ R

def MvpolyPolyClosedStruct : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (A : Subalgebra k K) (x : ι → K),
  Algebra.adjoin k (range x) = A → IsClosedEmbedding (PolynomialRingsNs1702.suppCoeffDef x : PolynomialRingsNs1702 A → ι → ℂ) ∧
    range (PolynomialRingsNs1702.suppCoeffDef x : PolynomialRingsNs1702 A → ι → ℂ) = {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0}

def PolynomialRingsStruct150 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (z : Fin n → K) (a : Fin n → ℕ), A.FG → IsChart y A z a →
    IsTranscendenceBasis k z → IsLocalHomeomorph (PolynomialRingsNs1702.suppCoeffDef z : PolynomialRingsNs1702 A → Space2 n)

def IsContCompactExistsPred : Prop := ∀ (n : ℕ) (E : Type) [TopologicalSpace E] (p : E → Space2 n) (Q : Set E),
  IsLocalHomeomorph p → IsCompact Q → ∃ (N : ℕ) (c : Fin N → Space2 n) (r : Fin N → ℝ) (Φ : Fin N → Space2 n → E),
    (∀ γ, 0 < r γ ∧ ContinuousOn (Φ γ) (closedBall (c γ) (2 * r γ)) ∧ ∀ ζ ∈ closedBall (c γ) (2 * r γ), p (Φ γ ζ) = ζ) ∧
      ∀ x ∈ Q, ∃ γ, p x ∈ ball (c γ) (r γ) ∧ Φ γ (p x) = x

def MvpolyPolyContStruct8 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (A R : Subalgebra k K)
  [IsFractionRing A K] [Nonempty (PolynomialRingsNs1702 R)] (z : Fin n → K), A ≤ R → R.FG → (∀ i, z i ∈ A) → IsTranscendenceBasis k z →
  ∃ (H : MvPolynomial (Fin n) ℂ) (e : PolynomialRingsNs1702 A → PolynomialRingsNs1702 R), H ≠ 0 ∧ ContinuousOn e {φ | MvPolynomial.eval (φ.suppCoeffDef z) H ≠ 0} ∧
    ∀ φ : PolynomialRingsNs1702 A, MvPolynomial.eval (φ.suppCoeffDef z) H ≠ 0 → ∀ ψ : PolynomialRingsNs1702 R, ψ = e φ ↔ ∀ s ∈ A, ψ.val s = φ.val s

def PolynomialRingsNs82 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (R : Subalgebra k K)
  (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n) (ξ z : Fin n → K) (D : Fin n → Derivation k K K), PolynomialRingsStruct86 U ξ D → (∀ i, z i ∈ R) →
  matrix_linear_eq_lem_128 D z ≠ 0 → (matrix_linear_eq_lem_128 D z)⁻¹ ∈ R → U.Indep (fun i => PolynomialRingsNs1702.val (z i)) 1 ∧ ∀ H : MvPolynomial (Fin n) ℂ, H ≠ 0 →
    ∃ V J, U.IsCoeffEqZeroPred6 V J ∧ V.Ω = {φ ∈ U.Ω | MvPolynomial.eval (φ.suppCoeffDef z) V.Δ ≠ 0} ∧
      (∀ ζ, MvPolynomial.eval ζ V.Δ ≠ 0 → MvPolynomial.eval ζ H ≠ 0) ∧
        ∀ φ ∈ V.Ω, V.p φ = φ.suppCoeffDef z ∧ J φ = φ.val (matrix_linear_eq_lem_128 D z)

def IsPolynomialRingsPropPred46 (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {y : Fin (d + 2) → K}
    {R : Subalgebra k K}, MatrixLinearNs52 k y n → MatrixLinearNs626 (PolynomialRingsNs1702 R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d c : ℕ) (y : Fin (d + 2) → K) (A : MatrixLinearNs52 k y n)
    (R : Subalgebra k K) (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n), Function.Injective y → y 0 = 0 → y 1 = 1 → A.IsPolynomialRingsExistsPred340 c → A.MatrixLinearNs364 R →
      PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D → P A U c

def IsPolynomialRingsExistsPred254 : Prop := IsPolynomialRingsPropPred46 fun A U _ => ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → ArtinGaloisNs88 _ _),
  CoreArithmeticNs150 U T ∧ ∀ γ, A.IsDisc (b γ) (T γ)

def IsPolynomialRingsEqPred1566 : Prop := IsPolynomialRingsPropPred46 fun {_ _} _ _ _ _ {_ _ y _} A U c => U.IsContInjEqZeroPred (PolynomialRingsNs1702.suppCoeffDef y) ∧
  ∀ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → ArtinGaloisNs88 _ _), CoreArithmeticNs150 U T → (∀ γ, A.IsDisc (b γ) (T γ)) →
    IsAbsExistsPred288 U (PolynomialRingsNs1702.suppCoeffDef y) (A.mvpolyPolyIdealDef U c) T (fun γ => PolynomialRingsNs1702.val (A.σ (b γ))) (A.a ∘ b) c

def MvpolyPolySubmoduleStruct8 : Prop := IsPolynomialRingsPropPred46 fun {k K} _ _ _ _ {_ _ y _} A U c => ∀ q : ℕ, 0 < q →
  U.EffectiveForm (A.mvpolyPolyIdealDef U c - IsSuppAbsLePred (PolynomialRingsNs1702.suppCoeffDef y) + (q : ℝ)⁻¹ • U.α) → ∃ (e : ℕ) (f : K), 0 < e ∧ f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ j, ∃ i,
      O.valuation (y j ^ (e * q) * f) ≤ O.valuation (A.coreArithmeticDef_1754 b) ^ (e * q) * O.valuation (A.w (A.o i)) ^ e

end Arithmetic2.MilnorWood.MatrixLinearNs110
