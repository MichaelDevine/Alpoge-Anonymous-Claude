import Proofs.Measure.MeasureMvpolyPoly4
import Proofs.Measure.MeasureIntegrableIntegral18

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff

namespace aux_sym_5167.AuxNs3700
open AuxNs5459

variable {n : ℕ}

def auxDef_12876 (c : ℝ) (w : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : Prop :=
  ∀ ψ : AuxStruct22 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → matrixDetComplexDef_14 c ψ y

def matrixDetComplexDef_40 (f : AuxStruct22 n → AuxStruct22 n) (y : AuxStruct22 n) : ℝ := ‖(Matrix.of fun j => fderiv ℂ f y (aux_decl_1015 j)).det‖ ^ 2

def aux_sym_10249 (ρ : AuxStruct22 n → ℝ) (τ : ℝ) (a w : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : ℝ :=
  sInf ((fun σ => aux_sym_3757 ρ (Real.exp σ) w y - τ * σ - τ * Real.log (a y - σ)) '' Iio (a y))

def aux_sym_308 (ε x : ℝ) : ℝ := if x ≤ 1 then Real.log (max x ε) + 1 - x else 0

def complexDef_297 (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) : Prop := ∀ U t, Z.auxDef_2664 U t →
  ContDiffOn ℝ ∞ (fun ξ => W (ξ, t ξ)) U ∧ ∀ y ∈ U, ∀ v, 0 ≤ aux_sym_3547 (fun ξ => W (ξ, t ξ)) y v

def auxDef_9499 (Z : aux_sym_280 n) (μ : ℝ) (Q : Set (AuxStruct22 n) → Set (AuxStruct22 n) → (AuxStruct22 n → ℂ) → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (U K : Fin k → Set (AuxStruct22 n)) (t : Fin k → AuxStruct22 n → ℂ) (c : Fin k → ℝ),
    (∀ i, Z.auxDef_2664 (U i) (t i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ 0 < c i ∧ Q (U i) (K i) (t i) (c i)) ∧
    (Pairwise fun i j => ∀ ξ ∈ K i ∩ K j, t i ξ ≠ t j ξ) ∧ μ ≤ ∑ i, c i * (volume (K i)).toReal

def complexDef_98 (Z : aux_sym_280 n) (w : AuxStruct22 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  auxDef_9499 Z μ fun U _ t c => auxDef_2736 U c fun ξ => w (ξ, t ξ)

def complexDef_269 (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  auxDef_9499 Z μ fun _ K t c => ∀ y ∈ K, matrixDetComplexDef_14 c (fun ξ => W (ξ, t ξ)) y

def AuxNs664 (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  auxDef_9499 Z μ fun U _ t c => ∃ P : Matrix (Fin n) (Fin n) ℂ, c ≤ ‖P.det‖ ^ 2 ∧
    ∀ y ∈ U, ∀ v, aux_sym_1914 (P *ᵥ v) ≤ aux_sym_3547 (fun ξ => W (ξ, t ξ)) y v

def AuxNs348 (Z : aux_sym_280 n) (a : ℕ) (W : AuxStruct22 n × ℂ → ℝ) {k : ℕ} (h : Fin k → AuxStruct22 n × ℂ → ℂ) : Prop :=
  (∀ i, Z.complexDerivDef_10 (h i) ∧ Z.complexNormNnrealDef a (fun p => W p + Real.log (1 + aux_sym_1914 p.1)) (h i)) ∧
    ∀ c : Fin k → ℂ, (∀ p ∈ Z.aux_sym_8060, ∑ i, c i * h i p = 0) → c = 0

def matrixDetComplexDef_28 : Prop := ∀ (n : ℕ) (L : AuxStruct22 n →L[ℂ] AuxStruct22 n),
  (L.restrictScalars ℝ).det = ‖(Matrix.of fun j => L (aux_decl_1015 j)).det‖ ^ 2

def measureMvpolyComplexDef_3 : Prop := ∀ n : ℕ, (∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → volume {y | MvPolynomial.eval y f = 0} = 0) ∧
  ∀ (y : AuxStruct22 n) (r : ℝ), 0 < r → volume (ball y r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n)

def complexDef_101 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n) (U V S : Set (AuxStruct22 n)) (t u : AuxStruct22 n → ℂ), Z.auxDef_2664 U t →
  Z.auxDef_2664 V u → IsPreconnected S → S ⊆ U ∩ V → ∀ y ∈ S, t y = u y → EqOn t u S

def distDef_9 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (w ρ : AuxStruct22 n → ℝ), IsOpen Ω → AuxNs4801 Ω w → AuxNs1583 ρ →
  ∀ (y : AuxStruct22 n) (s : ℝ), 0 < s → closedBall y s ⊆ Ω →
    ContDiffAt ℝ ∞ (fun p : AuxStruct22 n × ℝ => aux_sym_3757 ρ p.2 w p.1) (y, s)

def complexDistNormDef_4 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (w ρ : AuxStruct22 n → ℝ), IsOpen Ω → complexDistDef_23 Ω w → AuxNs1583 ρ →
  ∀ (y : AuxStruct22 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω → ∀ v,
    0 ≤ aux_sym_3547 (fun p : AuxStruct22 n × ℂ => aux_sym_3757 ρ ‖p.2‖ w p.1) (y, s) v

def matrixDetComplexDef_65 : Prop := ∀ (n : ℕ) (Ω : Set (AuxStruct22 n)) (w ρ : AuxStruct22 n → ℝ) (c : ℝ), IsOpen Ω → complexDistDef_23 Ω w → AuxNs1583 ρ →
  auxDef_2736 Ω c w → ∀ (y : AuxStruct22 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω →
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) / 2 ≤ ∑ j, aux_sym_3547 (fun p : AuxStruct22 n × ℂ => aux_sym_3757 ρ ‖p.2‖ w p.1) (y, s) (M j, μ j)

def complexDerivContinuousDef : Prop := ∀ (n : ℕ) (U : Set (AuxStruct22 n)) (a : AuxStruct22 n → ℝ) (G : AuxStruct22 n × ℝ → ℝ), IsOpen U →
  ContinuousOn a U → (∀ y ∈ U, (∀ σ < a y, ContDiffAt ℝ ∞ G (y, σ) ∧ 0 < deriv (deriv fun x => G (y, x)) σ) ∧
    ∃ σ < a y, IsMinOn (fun x => G (y, x)) (Iio (a y)) σ) →
  ContDiffOn ℝ ∞ (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) U ∧ ∀ y ∈ U, ∃ σ < a y, ∀ v, ∃ μ : ℂ,
    aux_sym_3547 (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) y v =
      aux_sym_3547 (fun p : AuxStruct22 n × ℂ => G (p.1, p.2.re)) (y, σ) (v, μ)

def distExpDef : Prop := ∀ (n : ℕ) (Ω U : Set (AuxStruct22 n)) (w ρ a : AuxStruct22 n → ℝ) (τ : ℝ), IsOpen Ω → IsOpen U →
  complexDistDef_23 Ω w → AuxNs1583 ρ → 0 < τ → ContDiffOn ℝ ∞ a U →
  (∀ y ∈ U, closedBall y (Real.exp (a y)) ⊆ Ω ∧ ∀ v, aux_sym_3547 a y v ≤ 0) →
  ContDiffOn ℝ ∞ (aux_sym_10249 ρ τ a w) U ∧ ∀ y ∈ U, (∀ v, 0 ≤ aux_sym_3547 (aux_sym_10249 ρ τ a w) y v) ∧
    (∀ b, (∀ z ∈ closedBall y (Real.exp (a y)), w z ≤ b) → aux_sym_10249 ρ τ a w y ≤ b - τ * (a y - 1)) ∧
    ∀ c, auxDef_2736 Ω c w → matrixDetComplexDef_14 (c / 2 ^ n) (aux_sym_10249 ρ τ a w) y

def mvpolyPolyComplexDef_26 : Prop := ∀ (n N e b : ℕ) (Z : aux_sym_280 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : AuxStruct22 n × ℂ → ℝ) (a A μ τ : ℝ), 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.aux_sym_8326 ^ e) → Z.complexDef_258 w →
  (∀ p ∈ Z.aux_sym_8060, w p ≤ A + a * Real.log (1 + aux_sym_1914 p.1) - b * Real.log (aux_sym_1914 (Z.aux_sym_177 X e p))) → complexDef_98 Z w μ →
  ∃ (W : AuxStruct22 n × ℂ → ℝ) (A' : ℝ), complexDef_297 Z W ∧ complexDef_269 Z W (μ / 2 ^ n) ∧
    ∀ p ∈ Z.aux_sym_8060, W p ≤ A' + (a + τ) * Real.log (1 + aux_sym_1914 p.1) - b * Real.log (aux_sym_1914 (Z.aux_sym_177 X e p))

def matrixDetComplexDef_10 : Prop := ∀ (n : ℕ) (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) (c : ℝ), 0 < n → 0 < c → ContDiffAt ℝ 2 f y →
  matrixDetComplexDef_14 c f y → ∃ P : Matrix (Fin n) (Fin n) ℂ, c / 2 ≤ ‖P.det‖ ^ 2 ∧ ∀ᶠ z in 𝓝 y, ∀ v, aux_sym_1914 (P *ᵥ v) ≤ aux_sym_3547 f z v

def AuxNs304 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) (μ : ℝ), 0 < n → complexDef_297 Z W → complexDef_269 Z W μ →
  AuxNs664 Z W (μ / 4)

def auxDef_10182 : Prop := ∀ (n : ℕ) (K : Set (AuxStruct22 n)) (P : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ), IsCompact K → 0 < δ →
  ∃ (k : ℕ) (y : Fin k → AuxStruct22 n), (∀ i, y i ∈ K) ∧ (Pairwise fun i j => δ ≤ ‖P *ᵥ (y i - y j)‖) ∧
    ‖P.det‖ ^ 2 * (volume K).toReal ≤ k * (Real.pi * δ ^ 2) ^ n

def matrixComplexContinuousDef_2 : Prop := ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), Continuous (aux_sym_308 ε) ∧ (∀ x ≥ 0, aux_sym_308 ε x ≤ 0) ∧
  ∀ (n : ℕ) (U : Set (AuxStruct22 n)) (W : AuxStruct22 n → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (y : AuxStruct22 n) (N : ℝ), IsOpen U →
    0 ≤ N → ContDiffOn ℝ ∞ W U → (∀ ξ ∈ U, ∀ v, N * aux_sym_1914 (P *ᵥ v) ≤ aux_sym_3547 W ξ v) →
      auxDef_12526 U fun ξ => W ξ + N * aux_sym_308 ε (aux_sym_1914 (P *ᵥ (ξ - y)))

def matrixDef_2 (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) {k : ℕ} (U : Fin k → Set (AuxStruct22 n)) (t : Fin k → AuxStruct22 n → ℂ)
    (y : Fin k → AuxStruct22 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, Z.auxDef_2664 (U i) (t i) ∧ (P i).det ≠ 0 ∧ {ξ | aux_sym_1914 (P i *ᵥ (ξ - y i)) ≤ 1} ⊆ U i ∧
    ∀ ξ ∈ U i, ∀ v, (n + 1) * aux_sym_1914 (P i *ᵥ v) ≤ aux_sym_3547 (fun ζ => W (ζ, t i ζ)) ξ v) ∧
  Pairwise fun i j => ∀ ξ ∈ U i ∩ U j, t i ξ ≠ t j ξ

def matrixComplexDef_94 : Prop := ∀ (n k : ℕ) (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) (U : Fin k → Set (AuxStruct22 n))
  (t : Fin k → AuxStruct22 n → ℂ) (y : Fin k → AuxStruct22 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ), complexDef_297 Z W →
  matrixDef_2 Z W U t y P → ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), ∃ w, Z.complexDef_258 w ∧ (∀ p, w p ≤ W p) ∧
    ∀ i, ∀ ξ ∈ U i, w (ξ, t i ξ) = W (ξ, t i ξ) + (n + 1) * aux_sym_308 ε (aux_sym_1914 (P i *ᵥ (ξ - y i)))

def complexDistNormDef_2 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n), ∃ a : ℕ, ∀ (U : Set (AuxStruct22 n)) (t : AuxStruct22 n → ℂ) (y₀ : AuxStruct22 n)
  (r : ℝ), Z.auxDef_2664 U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : AuxStruct22 n × ℂ → ℝ) (g : AuxStruct22 n → ℂ),
    Z.complexDef_258 w → auxDef_8083 (ball y₀ r) g → ∃ h, Z.complexDerivDef_10 h ∧
      Z.complexNormNnrealDef a (fun p => w p + Real.log (1 + aux_sym_1914 p.1)) h ∧ ∀ V u, Z.auxDef_2664 V u →
        aux_sym_127 V (fun ξ => Z.aux_sym_10411 a ξ * ‖{ζ | u ζ = t ζ}.indicator g ξ - h (ξ, u ξ)‖ ^ 2)
            (fun ξ => w (ξ, u ξ) + Real.log (1 + aux_sym_1914 ξ)) ≤
          C * aux_sym_127 (ball y₀ r) (fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j))
            (fun ξ => w (ξ, t ξ) + Real.log (1 + aux_sym_1914 ξ))

def AuxNs2421 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n), ∃ a : ℕ, ∀ (k : ℕ) (W : AuxStruct22 n × ℂ → ℝ)
  (U : Fin k → Set (AuxStruct22 n)) (t : Fin k → AuxStruct22 n → ℂ) (y : Fin k → AuxStruct22 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
    complexDef_297 Z W → matrixDef_2 Z W U t y P → ∃ h : Fin k → AuxStruct22 n × ℂ → ℂ, AuxNs348 Z a W h

def auxDef_9662 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n) (W : AuxStruct22 n × ℂ → ℝ) (μ : ℝ), complexDef_297 Z W → AuxNs664 Z W μ →
  ∀ᶠ m : ℕ in atTop, complexDef_297 Z (fun p => m * W p) ∧ ∃ (k : ℕ) (U : Fin k → Set (AuxStruct22 n))
    (t : Fin k → AuxStruct22 n → ℂ) (y : Fin k → AuxStruct22 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
      matrixDef_2 Z (fun p => m * W p) U t y P ∧ μ * m ^ n ≤ k * (30 * (n + 1)) ^ n

def mvpolyPolyLinIndepDef : Prop := ∀ (n N e b : ℕ) (Z : aux_sym_280 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : AuxStruct22 n × ℂ → ℝ) (a A μ τ : ℝ), 0 < n → 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.aux_sym_8326 ^ e) → Z.complexDef_258 w →
  (∀ p ∈ Z.aux_sym_8060, w p ≤ A + a * Real.log (1 + aux_sym_1914 p.1) - b * Real.log (aux_sym_1914 (Z.aux_sym_177 X e p))) → complexDef_98 Z w μ →
  ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)),
    μ * m ^ n ≤ k * (240 * (n + 1)) ^ n ∧ LinearIndependent ℂ S ∧ ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ,
      ∀ p ∈ Z.aux_sym_8060, ‖aux_sym_636 (S i) p‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 X e p) ^ (b * m) ≤ B * (1 + aux_sym_1914 p.1) ^ (⌈m * (a + τ)⌉₊ + E)

def measureComplexDef : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n) (w : AuxStruct22 n × ℂ → ℝ) (η : AuxStruct22 n × ℂ → AuxStruct22 n) (Q : Set (AuxStruct22 n))
  (κ : ℝ), 0 < κ → IsOpen Q → Q ⊆ η '' Z.aux_sym_8060 → (∀ j, Z.complexDerivDef_10 fun p => η p j) →
  (∀ U t, Z.auxDef_2664 U t → (∀ ξ ∈ U, η (ξ, t ξ) ∈ Q) → ∀ ξ ∈ U,
    auxDef_12876 (κ * matrixDetComplexDef_40 (fun ζ => η (ζ, t ζ)) ξ) (fun ζ => w (ζ, t ζ)) ξ) → complexDef_98 Z w (κ * (volume Q).toReal / 4)

def auxDef_7425 : Prop := AuxNs5779 → complexDef_101
def auxDef_11991 : Prop := matrixComplexAnalyticDef_2 → integralComplexDistDef → distDef_9 → complexDistNormDef_4
def auxDef_5167 : Prop := matrixComplexAnalyticDef_2 → auxDef_10703 → AuxNs1764 → distDef_9 → matrixDetComplexDef_65
def auxDef_4759 : Prop := matrixComplexAnalyticDef_2 → AuxNs1989 → distDef_9 → complexDistNormDef_4 → matrixDetComplexDef_65 → complexDerivContinuousDef → distExpDef
def auxDef_9728 : Prop := matrixComplexAnalyticDef_2 → sum_aux_7 → auxDef_10703 → AuxNs1989 → AuxNs5779 → complexDef_101 → distExpDef → mvpolyPolyComplexDef_26
def auxDef_2412 : Prop := matrixComplexAnalyticDef_2 → auxDef_13229 → matrixDetComplexDef_10
def auxDef_11747 : Prop := matrixDetComplexDef_10 → AuxNs304
def auxDef_13388 : Prop := matrixDetComplexDef_28 → measureMvpolyComplexDef_3 → auxDef_10182
def auxDef_1473 : Prop := matrixComplexAnalyticDef_2 → sum_aux_7 → matrixComplexContinuousDef_2
def auxDef_7620 : Prop := complexDef_101 → matrixComplexContinuousDef_2 → matrixComplexDef_94
def auxDef_12290 : Prop := matrixComplexAnalyticDef_2 → AuxNs2591 → auxDef_10703 → complexDerivNormDef_11 → AuxNs5779 → complexDef_281 → complexDistNormDef_2
def AuxNs511 : Prop := AuxNs2591 → measureMvpolyComplexDef_3 → matrixComplexDef_94 → complexDistNormDef_2 → AuxNs2421
def auxDef_2265 : Prop := auxDef_10182 → auxDef_9662
def auxDef_9975 : Prop := mvpolyEvalDef_2 → mvpolyPolyComplexDef_7 → mvpolyPolyComplexDef_26 → AuxNs304 → auxDef_9662 → AuxNs2421 →
  mvpolyPolyLinIndepDef
def auxDef_2479 : Prop := AuxNs2591 → AuxNs5779 → matrixDetComplexDef_28 → measureComplexDef

end aux_sym_5167.AuxNs3700
