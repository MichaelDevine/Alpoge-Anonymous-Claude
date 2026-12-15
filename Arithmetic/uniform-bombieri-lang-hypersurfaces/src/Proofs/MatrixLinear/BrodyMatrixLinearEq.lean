import Proofs.MatrixLinear.HyperbolicAbelianHeights36
import Proofs.MatrixLinear.HyperbolicMvpolyPolyMvpoly

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff

namespace Arithmetic2.Brody
open Hyperbolic

variable {n : ℕ}

def IsMatrixLinearEqPred1816 (c : ℝ) (w : Space2 n → ℝ) (y : Space2 n) : Prop :=
  ∀ ψ : Space2 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → IsMatrixDetNormLePred2 c ψ y

def matrixDetDerivDef_2 (f : Space2 n → Space2 n) (y : Space2 n) : ℝ := ‖(Matrix.of fun j => fderiv ℂ f y (convexMeasureDef_898 j)).det‖ ^ 2

def logExpDef_12 (ρ : Space2 n → ℝ) (τ : ℝ) (a w : Space2 n → ℝ) (y : Space2 n) : ℝ :=
  sInf ((fun σ => integralDef_14 ρ (Real.exp σ) w y - τ * σ - τ * Real.log (a y - σ)) '' Iio (a y))

def artin_galois_exists_lem_16 (ε x : ℝ) : ℝ := if x ≤ 1 then Real.log (max x ε) + 1 - x else 0

def IsMatrixLinearLePred86 (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) : Prop := ∀ U t, Z.IsDiffOnDiffMemPred U t →
  ContDiffOn ℝ ∞ (fun ξ => W (ξ, t ξ)) U ∧ ∀ y ∈ U, ∀ v, 0 ≤ derivDef_60 (fun ξ => W (ξ, t ξ)) y v

def IsMeasurableExistsPred4 (Z : CombinatoricsGraphNs30 n) (μ : ℝ) (Q : Set (Space2 n) → Set (Space2 n) → (Space2 n → ℂ) → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (U K : Fin k → Set (Space2 n)) (t : Fin k → Space2 n → ℂ) (c : Fin k → ℝ),
    (∀ i, Z.IsDiffOnDiffMemPred (U i) (t i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ 0 < c i ∧ Q (U i) (K i) (t i) (c i)) ∧
    (Pairwise fun i j => ∀ ξ ∈ K i ∩ K j, t i ξ ≠ t j ξ) ∧ μ ≤ ∑ i, c i * (volume (K i)).toReal

def IsMatrixLinearEqPred250 (Z : CombinatoricsGraphNs30 n) (w : Space2 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  IsMeasurableExistsPred4 Z μ fun U _ t c => IsConvexMeasureMemPred2 U c fun ξ => w (ξ, t ξ)

def IsMatrixLinearMemPred38 (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  IsMeasurableExistsPred4 Z μ fun _ K t c => ∀ y ∈ K, IsMatrixDetNormLePred2 c (fun ξ => W (ξ, t ξ)) y

def SchemesCurvesNs68 (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  IsMeasurableExistsPred4 Z μ fun U _ t c => ∃ P : Matrix (Fin n) (Fin n) ℂ, c ≤ ‖P.det‖ ^ 2 ∧
    ∀ y ∈ U, ∀ v, matrixNormSumDef (P *ᵥ v) ≤ derivDef_60 (fun ξ => W (ξ, t ξ)) y v

def PolynomialRingsNs88 (Z : CombinatoricsGraphNs30 n) (a : ℕ) (W : Space2 n × ℂ → ℝ) {k : ℕ} (h : Fin k → Space2 n × ℂ → ℂ) : Prop :=
  (∀ i, Z.IsDiffOnDiffEqPred (h i) ∧ Z.IsMvpolyPolyNormExistsPred a (fun p => W p + Real.log (1 + matrixNormSumDef p.1)) (h i)) ∧
    ∀ c : Fin k → ℂ, (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∑ i, c i * h i p = 0) → c = 0

def IsMatrixDetNormEqPred : Prop := ∀ (n : ℕ) (L : Space2 n →L[ℂ] Space2 n),
  (L.restrictScalars ℝ).det = ‖(Matrix.of fun j => L (convexMeasureDef_898 j)).det‖ ^ 2

def IsMvpolyPolyAbsNeZeroPred10 : Prop := ∀ n : ℕ, (∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → volume {y | MvPolynomial.eval y f = 0} = 0) ∧
  ∀ (y : Space2 n) (r : ℝ), 0 < r → volume (ball y r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n)

def IsMatrixLinearMemPred12 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n) (U V S : Set (Space2 n)) (t u : Space2 n → ℂ), Z.IsDiffOnDiffMemPred U t →
  Z.IsDiffOnDiffMemPred V u → IsPreconnected S → S ⊆ U ∩ V → ∀ y ∈ S, t y = u y → EqOn t u S

def IsMatrixLinearLtPred28 : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (w ρ : Space2 n → ℝ), IsOpen Ω → ConvexMeasureNs1542 Ω w → ConvexMeasureNs466 ρ →
  ∀ (y : Space2 n) (s : ℝ), 0 < s → closedBall y s ⊆ Ω →
    ContDiffAt ℝ ∞ (fun p : Space2 n × ℝ => integralDef_14 ρ p.2 w p.1) (y, s)

def IsNormNeZeroPred8 : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (w ρ : Space2 n → ℝ), IsOpen Ω → IsConvexMeasureLePred104 Ω w → ConvexMeasureNs466 ρ →
  ∀ (y : Space2 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω → ∀ v,
    0 ≤ derivDef_60 (fun p : Space2 n × ℂ => integralDef_14 ρ ‖p.2‖ w p.1) (y, s) v

def IsMatrixDetNormNeZeroPred4 : Prop := ∀ (n : ℕ) (Ω : Set (Space2 n)) (w ρ : Space2 n → ℝ) (c : ℝ), IsOpen Ω → IsConvexMeasureLePred104 Ω w → ConvexMeasureNs466 ρ →
  IsConvexMeasureMemPred2 Ω c w → ∀ (y : Space2 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω →
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) / 2 ≤ ∑ j, derivDef_60 (fun p : Space2 n × ℂ => integralDef_14 ρ ‖p.2‖ w p.1) (y, s) (M j, μ j)

def IsContDerivExistsPred : Prop := ∀ (n : ℕ) (U : Set (Space2 n)) (a : Space2 n → ℝ) (G : Space2 n × ℝ → ℝ), IsOpen U →
  ContinuousOn a U → (∀ y ∈ U, (∀ σ < a y, ContDiffAt ℝ ∞ G (y, σ) ∧ 0 < deriv (deriv fun x => G (y, x)) σ) ∧
    ∃ σ < a y, IsMinOn (fun x => G (y, x)) (Iio (a y)) σ) →
  ContDiffOn ℝ ∞ (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) U ∧ ∀ y ∈ U, ∃ σ < a y, ∀ v, ∃ μ : ℂ,
    derivDef_60 (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) y v =
      derivDef_60 (fun p : Space2 n × ℂ => G (p.1, p.2.re)) (y, σ) (v, μ)

def IsExpLePred18 : Prop := ∀ (n : ℕ) (Ω U : Set (Space2 n)) (w ρ a : Space2 n → ℝ) (τ : ℝ), IsOpen Ω → IsOpen U →
  IsConvexMeasureLePred104 Ω w → ConvexMeasureNs466 ρ → 0 < τ → ContDiffOn ℝ ∞ a U →
  (∀ y ∈ U, closedBall y (Real.exp (a y)) ⊆ Ω ∧ ∀ v, derivDef_60 a y v ≤ 0) →
  ContDiffOn ℝ ∞ (logExpDef_12 ρ τ a w) U ∧ ∀ y ∈ U, (∀ v, 0 ≤ derivDef_60 (logExpDef_12 ρ τ a w) y v) ∧
    (∀ b, (∀ z ∈ closedBall y (Real.exp (a y)), w z ≤ b) → logExpDef_12 ρ τ a w y ≤ b - τ * (a y - 1)) ∧
    ∀ c, IsConvexMeasureMemPred2 Ω c w → IsMatrixDetNormLePred2 (c / 2 ^ n) (logExpDef_12 ρ τ a w) y

def IsMvpolyPolyLogExistsPred14 : Prop := ∀ (n N e b : ℕ) (Z : CombinatoricsGraphNs30 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space2 n × ℂ → ℝ) (a A μ τ : ℝ), 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e) → Z.IsMatrixLinearEqPred802 w →
  (∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + a * Real.log (1 + matrixNormSumDef p.1) - b * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p))) → IsMatrixLinearEqPred250 Z w μ →
  ∃ (W : Space2 n × ℂ → ℝ) (A' : ℝ), IsMatrixLinearLePred86 Z W ∧ IsMatrixLinearMemPred38 Z W (μ / 2 ^ n) ∧
    ∀ p ∈ Z.matrix_linear_nonempty_lem_12, W p ≤ A' + (a + τ) * Real.log (1 + matrixNormSumDef p.1) - b * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p))

def IsMatrixDetNormEventuallyPred : Prop := ∀ (n : ℕ) (f : Space2 n → ℝ) (y : Space2 n) (c : ℝ), 0 < n → 0 < c → ContDiffAt ℝ 2 f y →
  IsMatrixDetNormLePred2 c f y → ∃ P : Matrix (Fin n) (Fin n) ℂ, c / 2 ≤ ‖P.det‖ ^ 2 ∧ ∀ᶠ z in 𝓝 y, ∀ v, matrixNormSumDef (P *ᵥ v) ≤ derivDef_60 f z v

def CoreArithmeticNs154 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) (μ : ℝ), 0 < n → IsMatrixLinearLePred86 Z W → IsMatrixLinearMemPred38 Z W μ →
  SchemesCurvesNs68 Z W (μ / 4)

def IsMvpolyPolyInjExistsPred12 : Prop := ∀ (n : ℕ) (K : Set (Space2 n)) (P : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ), IsCompact K → 0 < δ →
  ∃ (k : ℕ) (y : Fin k → Space2 n), (∀ i, y i ∈ K) ∧ (Pairwise fun i j => δ ≤ ‖P *ᵥ (y i - y j)‖) ∧
    ‖P.det‖ ^ 2 * (volume K).toReal ≤ k * (Real.pi * δ ^ 2) ^ n

def IsContMatrixLePred : Prop := ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), Continuous (artin_galois_exists_lem_16 ε) ∧ (∀ x ≥ 0, artin_galois_exists_lem_16 ε x ≤ 0) ∧
  ∀ (n : ℕ) (U : Set (Space2 n)) (W : Space2 n → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (y : Space2 n) (N : ℝ), IsOpen U →
    0 ≤ N → ContDiffOn ℝ ∞ W U → (∀ ξ ∈ U, ∀ v, N * matrixNormSumDef (P *ᵥ v) ≤ derivDef_60 W ξ v) →
      IsConvexMeasureLePred128 U fun ξ => W ξ + N * artin_galois_exists_lem_16 ε (matrixNormSumDef (P *ᵥ (ξ - y)))

def IsMatrixPropPred (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) {k : ℕ} (U : Fin k → Set (Space2 n)) (t : Fin k → Space2 n → ℂ)
    (y : Fin k → Space2 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, Z.IsDiffOnDiffMemPred (U i) (t i) ∧ (P i).det ≠ 0 ∧ {ξ | matrixNormSumDef (P i *ᵥ (ξ - y i)) ≤ 1} ⊆ U i ∧
    ∀ ξ ∈ U i, ∀ v, (n + 1) * matrixNormSumDef (P i *ᵥ v) ≤ derivDef_60 (fun ζ => W (ζ, t i ζ)) ξ v) ∧
  Pairwise fun i j => ∀ ξ ∈ U i ∩ U j, t i ξ ≠ t j ξ

def IsMatrixExistsPred104 : Prop := ∀ (n k : ℕ) (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) (U : Fin k → Set (Space2 n))
  (t : Fin k → Space2 n → ℂ) (y : Fin k → Space2 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ), IsMatrixLinearLePred86 Z W →
  IsMatrixPropPred Z W U t y P → ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), ∃ w, Z.IsMatrixLinearEqPred802 w ∧ (∀ p, w p ≤ W p) ∧
    ∀ i, ∀ ξ ∈ U i, w (ξ, t i ξ) = W (ξ, t i ξ) + (n + 1) * artin_galois_exists_lem_16 ε (matrixNormSumDef (P i *ᵥ (ξ - y i)))

def IsLogNormAbsExistsPred : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n), ∃ a : ℕ, ∀ (U : Set (Space2 n)) (t : Space2 n → ℂ) (y₀ : Space2 n)
  (r : ℝ), Z.IsDiffOnDiffMemPred U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : Space2 n × ℂ → ℝ) (g : Space2 n → ℂ),
    Z.IsMatrixLinearEqPred802 w → IsSuppSubsetPred4 (ball y₀ r) g → ∃ h, Z.IsDiffOnDiffEqPred h ∧
      Z.IsMvpolyPolyNormExistsPred a (fun p => w p + Real.log (1 + matrixNormSumDef p.1)) h ∧ ∀ V u, Z.IsDiffOnDiffMemPred V u →
        mass_2 V (fun ξ => Z.abelian_heights_eq_lem_3072 a ξ * ‖{ζ | u ζ = t ζ}.indicator g ξ - h (ξ, u ξ)‖ ^ 2)
            (fun ξ => w (ξ, u ξ) + Real.log (1 + matrixNormSumDef ξ)) ≤
          C * mass_2 (ball y₀ r) (fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j))
            (fun ξ => w (ξ, t ξ) + Real.log (1 + matrixNormSumDef ξ))

def ArtinGaloisNs1062 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n), ∃ a : ℕ, ∀ (k : ℕ) (W : Space2 n × ℂ → ℝ)
  (U : Fin k → Set (Space2 n)) (t : Fin k → Space2 n → ℂ) (y : Fin k → Space2 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
    IsMatrixLinearLePred86 Z W → IsMatrixPropPred Z W U t y P → ∃ h : Fin k → Space2 n × ℂ → ℂ, PolynomialRingsNs88 Z a W h

def IsMatrixLinearExistsPred420 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n) (W : Space2 n × ℂ → ℝ) (μ : ℝ), IsMatrixLinearLePred86 Z W → SchemesCurvesNs68 Z W μ →
  ∀ᶠ m : ℕ in atTop, IsMatrixLinearLePred86 Z (fun p => m * W p) ∧ ∃ (k : ℕ) (U : Fin k → Set (Space2 n))
    (t : Fin k → Space2 n → ℂ) (y : Fin k → Space2 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
      IsMatrixPropPred Z (fun p => m * W p) U t y P ∧ μ * m ^ n ≤ k * (30 * (n + 1)) ^ n

def IsMvpolyPolyLinIndepEventuallyPred : Prop := ∀ (n N e b : ℕ) (Z : CombinatoricsGraphNs30 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space2 n × ℂ → ℝ) (a A μ τ : ℝ), 0 < n → 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e) → Z.IsMatrixLinearEqPred802 w →
  (∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + a * Real.log (1 + matrixNormSumDef p.1) - b * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p))) → IsMatrixLinearEqPred250 Z w μ →
  ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)),
    μ * m ^ n ≤ k * (240 * (n + 1)) ^ n ∧ LinearIndependent ℂ S ∧ ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ,
      ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖abelianHeightsDef_36 (S i) p‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ (b * m) ≤ B * (1 + matrixNormSumDef p.1) ^ (⌈m * (a + τ)⌉₊ + E)

def IsMatrixLinearLtPred4 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n) (w : Space2 n × ℂ → ℝ) (η : Space2 n × ℂ → Space2 n) (Q : Set (Space2 n))
  (κ : ℝ), 0 < κ → IsOpen Q → Q ⊆ η '' Z.matrix_linear_nonempty_lem_12 → (∀ j, Z.IsDiffOnDiffEqPred fun p => η p j) →
  (∀ U t, Z.IsDiffOnDiffMemPred U t → (∀ ξ ∈ U, η (ξ, t ξ) ∈ Q) → ∀ ξ ∈ U,
    IsMatrixLinearEqPred1816 (κ * matrixDetDerivDef_2 (fun ζ => η (ζ, t ζ)) ξ) (fun ζ => w (ζ, t ζ)) ξ) → IsMatrixLinearEqPred250 Z w (κ * (volume Q).toReal / 4)

def IsMatrixLinearEqPred1026 : Prop := LinearRecurrenceNs140 → IsMatrixLinearMemPred12
def IsMatrixLinearEqPred1684 : Prop := IsMatrixExistsPred148 → IsLogNormIntegralMemPred → IsMatrixLinearLtPred28 → IsNormNeZeroPred8
def IsMatrixLinearEqPred680 : Prop := IsMatrixExistsPred148 → IsConvexMeasureIffPred16 → TensorLiouvilleNs64 → IsMatrixLinearLtPred28 → IsMatrixDetNormNeZeroPred4
def IsMatrixLinearEqPred610 : Prop := IsMatrixExistsPred148 → ConvexMeasureNs608 → IsMatrixLinearLtPred28 → IsNormNeZeroPred8 → IsMatrixDetNormNeZeroPred4 → IsContDerivExistsPred → IsExpLePred18
def IsMatrixLinearEqPred1344 : Prop := IsMatrixExistsPred148 → CoreArithmeticStruct482 → IsConvexMeasureIffPred16 → ConvexMeasureNs608 → LinearRecurrenceNs140 → IsMatrixLinearMemPred12 → IsExpLePred18 → IsMvpolyPolyLogExistsPred14
def IsMatrixLinearEqPred304 : Prop := IsMatrixExistsPred148 → IsConvexMeasureLePred142 → IsMatrixDetNormEventuallyPred
def IsCoreArithmeticEqPred2498 : Prop := IsMatrixDetNormEventuallyPred → CoreArithmeticNs154
def IsMatrixLinearEqPred1890 : Prop := IsMatrixDetNormEqPred → IsMvpolyPolyAbsNeZeroPred10 → IsMvpolyPolyInjExistsPred12
def IsMatrixLinearEqPred182 : Prop := IsMatrixExistsPred148 → CoreArithmeticStruct482 → IsContMatrixLePred
def IsMatrixLinearEqPred1050 : Prop := IsMatrixLinearMemPred12 → IsContMatrixLePred → IsMatrixExistsPred104
def IsMatrixLinearEqPred1722 : Prop := IsMatrixExistsPred148 → ConvexMeasureNs814 → IsConvexMeasureIffPred16 → IsDiffOnDiffNormExistsPred4 → LinearRecurrenceNs140 → IsDiffOnDiffNormExistsPred2 → IsLogNormAbsExistsPred
def MatrixLinearNs154 : Prop := ConvexMeasureNs814 → IsMvpolyPolyAbsNeZeroPred10 → IsMatrixExistsPred104 → IsLogNormAbsExistsPred → ArtinGaloisNs1062
def IsMatrixLinearEqPred284 : Prop := IsMvpolyPolyInjExistsPred12 → IsMatrixLinearExistsPred420
def IsMatrixLinearEqPred1374 : Prop := IsDerivTotDegNormExistsPred → IsMvpolyPolyNatDegExistsPred2 → IsMvpolyPolyLogExistsPred14 → CoreArithmeticNs154 → IsMatrixLinearExistsPred420 → ArtinGaloisNs1062 →
  IsMvpolyPolyLinIndepEventuallyPred
def IsMatrixLinearEqPred314 : Prop := ConvexMeasureNs814 → LinearRecurrenceNs140 → IsMatrixDetNormEqPred → IsMatrixLinearLtPred4

end Arithmetic2.Brody
