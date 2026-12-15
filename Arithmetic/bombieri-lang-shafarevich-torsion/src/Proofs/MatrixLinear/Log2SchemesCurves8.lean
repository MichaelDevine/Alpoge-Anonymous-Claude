import Proofs.PolynomialRings.HyperbolicChain2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

def schemes_curves_prop_lem_8 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space2 N) (c : Space2 R) : Space2 P :=
  fun l => ∑ i, c i * MvPolynomial.eval y (σ i l)

structure Pair (N n : ℕ) extends Cone N n where
  R : ℕ
  P : ℕ
  s : ℕ
  e : ℕ
  k : ℕ
  field : Fin R → Fin N → MvPolynomial (Fin N) ℂ
  value : Fin R → Fin P → MvPolynomial (Fin N) ℂ
  euler : Fin P → MvPolynomial (Fin N) ℂ
  idealAbsDef_24 : Fin s → MvPolynomial (Fin N) ℂ
  degrees : (∀ i l, (field i l).IsHomogeneous e) ∧ (∀ i a, (value i a).IsHomogeneous (e + k)) ∧
    ∀ a, (euler a).IsHomogeneous (k + 1)
  polynomial_rings_prop_lem_2038 : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.matrix_linear_nonempty_lem_12,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (idealAbsDef_24 l)) = MvPolynomial.eval y (∑ l', A l' * idealAbsDef_24 l')
  fibre : ∀ y ∈ toCone.matrix_linear_nonempty_lem_12, (∀ c, toCone.ConvexMeasureConeNs6 y (schemes_curves_prop_lem_8 field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, schemes_curves_prop_lem_8 value y c = 0 → schemes_curves_prop_lem_8 field y c = 0) ∧
    (∃ c, schemes_curves_prop_lem_8 field y c = y ∧ schemes_curves_prop_lem_8 value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.ConvexMeasureConeNs6 y V → ∃ c, schemes_curves_prop_lem_8 field y c = V) ↔ ∃ l, MvPolynomial.eval y (idealAbsDef_24 l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def tot_deg_ne_zero_lem_2 : Set (Space2 N) := {y ∈ C.matrix_linear_nonempty_lem_12 | ∃ l, MvPolynomial.eval y (C.idealAbsDef_24 l) ≠ 0}

def mvpolyPolyCoeffDef (y : Space2 N) (c : Fin n → Space2 C.R) : Fin (n + 1) → Space2 C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => schemes_curves_prop_lem_8 C.value y (c j)

def LinearRecurrenceNs4 (y : Space2 N) (c : Fin n → Space2 C.R) : Prop := y ∈ C.matrix_linear_nonempty_lem_12 ∧ LinearIndependent ℂ (C.mvpolyPolyCoeffDef y c)

def logDef_16 (δ : ℝ) (φ : Space2 N → ℝ) (y : Space2 N) (c : Fin n → Space2 C.R) : ℝ :=
  (1 + δ) * Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (matrixNormSumDef y) + φ y

def ArtinGaloisNs1820 (K : Space2 N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.matrix_linear_nonempty_lem_12 ∧
  (∀ y ∈ C.matrix_linear_nonempty_lem_12, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → Space2 N) (c : ℂ → Fin n → Space2 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.LinearRecurrenceNs4 (X t) (c t)) →
      derivDef_60 (fun t => Real.log (matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X t) (c t)))) z 1 = convexMeasureDef_116 (Matrix.of (K (X z))) (deriv X z)

def IsDisc (X : ℂ → Space2 N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.tot_deg_ne_zero_lem_2

def IsDerivLePred (x : Space2 N) (D : ℝ) : Prop := ∀ X, C.IsDisc X → X 0 = x → matrixNormDef x (deriv X 0) ≤ D

def CoreArithmeticNs166 (δ : ℝ) (x : Space2 N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → Space2 N) (c : ℂ → Fin n → Space2 C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.LinearRecurrenceNs4 (X z) (c z)) →
    C.logDef_16 δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.logDef_16 δ 0 (X z) (c z)) 0 1

def IsMatrixLinearMemPred36 (T : ℝ) (X : ℂ → Space2 N) (c : ℂ → Fin n → Space2 C.R) (L : ℂ → Fin (n + 1) → Space2 C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12 ∧ ∀ a b, L z a ⬝ᵥ C.mvpolyPolyCoeffDef (X z) (c z) b = if a = b then 1 else 0) ∧
    IsAnalyticDerivNormLePred T X ∧ IsAnalyticDerivNormLePred T c ∧ IsAnalyticDerivNormLePred T L

def MatrixLinearNs1594 (x : Space2 N) (A : ℝ) : Prop := ∀ c : Fin n → Space2 C.R, matrixMatrixDef_4 (C.mvpolyPolyCoeffDef x c) ≤
  Real.exp A * matrixNormSumDef x ^ ((n + 1) * C.k) * matrixMatrixDef_4 (Fin.cons x fun j => schemes_curves_prop_lem_8 C.field x (c j) : Fin (n + 1) → Space2 N)

end Pair

structure MatrixLinearClassesNs (N n : ℕ) extends Pair N n where
  matrix_linear_dvd_of_ideal_prime_lem : Space2 N → Fin N → Fin N → ℂ
  artin_galois_prop_lem_800 : toPair.ArtinGaloisNs1820 matrix_linear_dvd_of_ideal_prime_lem

namespace MatrixLinearClassesNs
variable (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ)

def sum_eq_lem_32 (y V : Space2 N) : ℝ :=
  (1 + δ) * convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V - ((n + 1) * (C.k + 1) - δ) * matrixNormDef y V + derivDef_60 φ y V

def IsExpSumExistsPred (y : Space2 N) : Prop := ∃ c, C.LinearRecurrenceNs4 y c ∧ ∑ j, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)) < n ∧
  Real.exp (-φ y) * matrixNormSumDef y ^ ((n + 1) * (C.k + 1)) < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)

def IsMatrixLinearMemPred60 : Prop := IsMatrixLinearNeZeroPred2 φ ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, C.IsExpSumExistsPred δ φ y

def IsAbsExistsPred38 (y : Space2 N) : ℝ := sInf {a | ∃ ψ, C.IsMatrixLinearMemPred60 δ ψ ∧ ψ y = a}

def derivLogNormDef (X : ℂ → Space2 N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.sum_eq_lem_32 δ φ (X z) (deriv X z)

def wittSubspaceDef_534 (ε : ℝ) (X : ℂ → Space2 N) : ℝ := matrixNormDef (X 0) (deriv X 0) - C.derivLogNormDef δ φ X - ε * derivIntegralDef X

def MatrixLinearNs106 (x : Space2 N) (X : ℂ → Space2 N) : Prop := C.toPair.IsDisc X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (ball 0 1)

def IsMvpolyPolyLePred (ε : ℝ) (x : Space2 N) (X : ℂ → Space2 N) : Prop :=
  C.MatrixLinearNs106 x X ∧ ∀ Y, C.MatrixLinearNs106 x Y → C.wittSubspaceDef_534 δ φ ε Y ≤ C.wittSubspaceDef_534 δ φ ε X

def IsMvpolyPolyPropPred76 (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.matrix_linear_nonempty_lem_12, matrixNormSumDef y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.LinearRecurrenceNs4 y c →
    (∀ ξ : Space2 C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → matrixNormSumDef (fun j => ξ ⬝ᵥ schemes_curves_prop_lem_8 C.value y (c j)) =
      convexMeasureDef_116 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)

end MatrixLinearClassesNs

def IsSumIffPred8 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.matrix_linear_nonempty_lem_12, (∃ c, C.LinearRecurrenceNs4 y c) ∧
  (∀ c, C.LinearRecurrenceNs4 y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), schemes_curves_prop_lem_8 C.value y b = a₀ • C.mvpolyPolyCoeffDef y c 0 +
      ∑ j, a j • schemes_curves_prop_lem_8 C.value y (c j) ∧ schemes_curves_prop_lem_8 C.field y b = a₀ • y + ∑ j, a j • schemes_curves_prop_lem_8 C.field y (c j)) ∧
    (y ∈ C.tot_deg_ne_zero_lem_2 ↔ C.IsFrame y (Fin.cons y fun j => schemes_curves_prop_lem_8 C.field y (c j)))) ∧
  (y ∈ C.tot_deg_ne_zero_lem_2 → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.tot_deg_ne_zero_lem_2) ∧ ∃ A, ∀ᶠ x in 𝓝[C.matrix_linear_nonempty_lem_12] y, C.MatrixLinearNs1594 x A) ∧
  ∀ (χ : Space2 n → Space2 N) (t₀ : Space2 n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.tot_deg_ne_zero_lem_2 →
    (∀ᶠ t in 𝓝 t₀, C.IsFrame (χ t) (derivDef_128 χ t)) → ∃ c : Space2 n → Fin n → Space2 C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.LinearRecurrenceNs4 (χ t) (c t) ∧ ∀ j, schemes_curves_prop_lem_8 C.field (χ t) (c t j) = fderiv ℂ χ t (convexMeasureDef_898 j)

def ArtinGaloisNs2006 : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.ArtinGaloisNs1820 K

def IsContMatrixAbsExistsPred2 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), IsMatrixLinearNeZeroPred2 φ →
  (∃ H : Space2 N → Fin N → Fin N → ℂ, ContinuousOn H C.matrix_linear_nonempty_lem_12 ∧ ∀ y ∈ C.matrix_linear_nonempty_lem_12, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.sum_eq_lem_32 δ φ y V = convexMeasureDef_116 (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.matrix_linear_nonempty_lem_12, |φ y| ≤ b ∧ ∀ V, |C.sum_eq_lem_32 δ φ y V| ≤ b * matrixNormDef y V ∧ |derivDef_60 φ y V| ≤ b * matrixNormDef y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.sum_eq_lem_32 δ φ (c • y) (c • V + a • y) = C.sum_eq_lem_32 δ φ y V) ∧
  (∀ (X : ℂ → Space2 N) (c : ℂ → Fin n → Space2 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.LinearRecurrenceNs4 (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.logDef_16 δ φ (X t) (c t)) z ∧
      derivDef_60 (fun t => C.logDef_16 δ φ (X t) (c t)) z 1 = C.sum_eq_lem_32 δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → Space2 N) (c : ℂ → Fin n → Space2 C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.LinearRecurrenceNs4 (X z) (c z)) → C.derivLogNormDef δ φ X =
      Real.circleAverage (fun z => C.logDef_16 δ φ (X z) (c z)) 0 1 - C.logDef_16 δ φ (X 0) (c 0)

def IsDerivLogAbsExistsPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), IsMatrixLinearNeZeroPred2 φ → ∃ b, ∀ x X,
  C.MatrixLinearNs106 x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.MatrixLinearNs106 x (fun z => X (r * z)) ∧
    derivIntegralDef (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) ∧
    |C.derivLogNormDef δ φ X - C.derivLogNormDef δ φ fun z => X (r * z)| ≤ b * derivIntegralDef X * (-Real.log r)

def IsMatrixLinearExistsPred616 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → Space2 N), ConvexMeasureAlgebraNs X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.IsMatrixLinearMemPred36 T (fun z => X (r * z)) c L

def IsTendstoNeZeroPred4 : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → Space2 N) (Y : ℂ → Space2 N), (∀ i, C.IsDisc (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.tot_deg_ne_zero_lem_2 → C.IsDisc Y

def IsMatrixLinearExistsPred570 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (x : Space2 N) (D : ℝ), IsMatrixLinearNeZeroPred2 φ →
  x ∈ C.tot_deg_ne_zero_lem_2 → C.toPair.IsDerivLePred x D → C.toPair.CoreArithmeticNs166 δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.IsMvpolyPolyLePred δ φ ε x X ∧
    ε * (1 + derivIntegralDef X) ≤ η ∧ C.derivLogNormDef δ φ X ≤ D

def Regular2 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (x : Space2 N) (ε : ℝ) (X : ℂ → Space2 N),
  IsMatrixLinearNeZeroPred2 φ → 0 < ε → C.IsMvpolyPolyLePred δ φ ε x X →
    ∃ Y, ConvexMeasureAlgebraNs Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.matrix_linear_nonempty_lem_12

def MatrixLinearNs824 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.IsMatrixLinearMemPred36 T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.IsMatrixLinearEqPred736 T X B M → C.IsMatrixLinearEqPred736 T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.IsMatrixLinearMemPred36 T' (fun z => exp (η z) • X z) c L'

def ArtinGaloisNs2698 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), C.IsMatrixLinearMemPred60 δ φ →
  ∃ h, C.IsMvpolyPolyPropPred76 δ φ h

def IsExpSumIntegralExistsPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), C.IsMatrixLinearMemPred60 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.IsMatrixLinearMemPred36 T X c L → (∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1) → ∃ b : ℂ → Fin n → Space2 C.R, IsAnalyticDerivNormLePred T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.LinearRecurrenceNs4 (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.sum_eq_lem_32 δ φ (X z) (schemes_curves_prop_lem_8 C.field (X z) (b z j)) ≤ n ∧
      ∑ j, matrixNormDef (X z) (schemes_curves_prop_lem_8 C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ matrixMatrixDef_4 (C.mvpolyPolyCoeffDef (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, derivDef_60 (fun t => matrixNormDef (X t) (t • schemes_curves_prop_lem_8 C.field (X t) (b t j))) z 1 ≤ A * (1 + derivIntegralDef X)

def IsDerivNormExistsPred : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : Space2 N × Space2 C.R → Space2 N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = schemes_curves_prop_lem_8 C.field y c) ∧ ∀ c ∈ closedBall (0 : Space2 C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.matrix_linear_nonempty_lem_12 → E (y, c) ∈ insert 0 C.matrix_linear_nonempty_lem_12) ∧ (y ∈ C.tot_deg_ne_zero_lem_2 → E (y, c) ∈ insert 0 C.tot_deg_ne_zero_lem_2)

def IsMatrixLinearExistsPred78 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → Space2 C.R),
  C.IsMatrixLinearMemPred36 T X c L → IsAnalyticDerivNormLePred T b → IsAnalyticDerivNormLePred T' (fun z => z • schemes_curves_prop_lem_8 C.field (X z) (b z)) ∧
    ∃ Y, C.ComplexAnalyticStruct8 ρ T' X (fun z => z • schemes_curves_prop_lem_8 C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.tot_deg_ne_zero_lem_2 → Y t z ∈ C.tot_deg_ne_zero_lem_2

def IsIntegrableEventuallyPred : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (ρ T : ℝ), IsMatrixLinearNeZeroPred2 φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.IsMatrixLinearMemPred36 T X c L → IsAnalyticDerivNormLePred T V → C.ComplexAnalyticStruct8 ρ T X V Y →
    CircleIntegrable (fun t => C.derivLogNormDef δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.derivLogNormDef δ φ (Y t)) 0 s ≤
      C.derivLogNormDef δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X z) (V z)) 0 1 + η)

def IsMatrixLinearExistsPred30 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ), 0 ≤ δ → C.IsMatrixLinearMemPred60 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.IsMatrixLinearMemPred36 T X c L → C.IsMatrixLinearEqPred736 T X B M → C.MatrixLinearNs106 x X →
    C.MatrixLinearNs1594 x v → (∀ Y, C.MatrixLinearNs106 x Y → C.wittSubspaceDef_534 δ φ ε Y ≤ C.wittSubspaceDef_534 δ φ ε X + θ) →
      -C.derivLogNormDef δ φ X - A * ε * (1 + derivIntegralDef X) - η - v ≤ φ x

def IsMatrixLinearLePred108 : Prop := ∀ (N n : ℕ) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (x : Space2 N) (D v : ℝ), 0 ≤ δ →
  C.IsMatrixLinearMemPred60 δ φ → x ∈ C.tot_deg_ne_zero_lem_2 → C.toPair.IsDerivLePred x D → C.toPair.CoreArithmeticNs166 δ x → C.MatrixLinearNs1594 x v → -D - v ≤ φ x

end Arithmetic2.Hyperbolic.Log2
