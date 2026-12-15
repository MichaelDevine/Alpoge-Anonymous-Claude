import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

def abelianHeightsDef_36 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space2 n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure CombinatoricsGraphNs30 (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  matrix_linear_eq_lem_10600 : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  matrix_linear_ne_zero_lem_192 : matrix_linear_eq_lem_10600 ≠ 0
  artin_galois_eq_lem_1140 : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C matrix_linear_eq_lem_10600

namespace CombinatoricsGraphNs30
variable (Z : CombinatoricsGraphNs30 n)

def matrix_linear_nonempty_lem_12 : Set (Space2 n × ℂ) := {p | abelianHeightsDef_36 Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ≠ 0}

def IsDiffOnDiffMemPred (U : Set (Space2 n)) (t : Space2 n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.matrix_linear_nonempty_lem_12

def IsDiffOnDiffEqPred (h : Space2 n × ℂ → ℂ) : Prop := ∀ U t, Z.IsDiffOnDiffMemPred U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def abelian_heights_eq_lem_3072 (a : ℕ) (ξ : Space2 n) : ℝ := (‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ / (2 + matrixNormSumDef ξ) ^ a) ^ a

def IsMatrixLinearEqPred802 (w : Space2 n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.IsDiffOnDiffMemPred U t → ConvexMeasureNs1542 U (fun ξ => w (ξ, t ξ)) ∧ IsConvexMeasureLePred128 U fun ξ => w (ξ, t ξ)

def IsMatrixLinearExistsPred520 (w : Space2 n × ℂ → ℝ) : Prop := ∀ U t, Z.IsDiffOnDiffMemPred U t → ConvexMeasureNs1542 U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, IsConvexMeasureMemPred2 (ball y r) c fun ξ => w (ξ, t ξ)

def IsMvpolyPolyNormExistsPred (a : ℕ) (w : Space2 n × ℂ → ℝ) (h : Space2 n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.IsDiffOnDiffMemPred U t →
  mass_2 U (fun ξ => Z.abelian_heights_eq_lem_3072 a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def artin_galois_eq_lem_56 {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : Space2 n × ℂ) : ι → ℂ :=
  fun i => abelianHeightsDef_36 (S i) p / MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ e

end CombinatoricsGraphNs30

def LinearRecurrenceNs140 : Prop := ∀ (n N e : ℕ) (Z : CombinatoricsGraphNs30 n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.matrix_linear_nonempty_lem_12.Nonempty ∧ (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ U t, Z.IsDiffOnDiffMemPred U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.matrix_linear_nonempty_lem_12] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.matrix_linear_nonempty_lem_12, Z.abelian_heights_eq_lem_3072 a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + matrixNormSumDef p.1) ^ a ∧ ∃ t, Z.IsDiffOnDiffMemPred (ball p.1 (Z.abelian_heights_eq_lem_3072 a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.abelian_heights_eq_lem_3072 a p.1), ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ ∧
      ‖Z.artin_galois_eq_lem_56 S e (ξ, t ξ) - Z.artin_galois_eq_lem_56 S e p‖ ≤ 1 / 2

def IsDiffOnDiffNormExistsPred2 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n), ∃ (Ω : Set (Space2 (n + 1))) (root : Space2 (n + 1) → ℂ) (a : ℕ),
  IsCompactAbsExistsPred Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.matrix_linear_nonempty_lem_12 ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.abelian_heights_eq_lem_3072 a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def IsLogNormExistsPred6 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n), ∃ a : ℕ, ∀ (U : Set (Space2 n)) (t : Space2 n → ℂ) (y₀ : Space2 n)
  (r : ℝ), Z.IsDiffOnDiffMemPred U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : Space2 n × ℂ → ℝ) (l : ℝ) (g : Space2 n → ℂ),
    Z.IsMatrixLinearEqPred802 w → 0 < l → IsSuppSubsetPred4 (ball y₀ r) g → ∃ h, Z.IsDiffOnDiffEqPred h ∧
      Z.IsMvpolyPolyNormExistsPred a (fun p => w p + l * Real.log (1 + matrixNormSumDef p.1)) h ∧
      ENNReal.ofReal l * mass_2 (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ)) ≤
        C * mass_2 (ball y₀ r) (fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + matrixNormSumDef ξ))

def IsMvpolyPolyNatDegExistsPred2 : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n), ∃ e : ℕ, ∀ h, Z.IsDiffOnDiffEqPred h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖h p‖ ≤ B * (1 + matrixNormSumDef p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, abelianHeightsDef_36 S p = MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * h p

def IsLogSumEventuallyPred : Prop := ∀ (n : ℕ) (Z : CombinatoricsGraphNs30 n) (w : Space2 n × ℂ → ℝ), 0 < n → Z.IsMatrixLinearExistsPred520 w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → Space2 n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.IsDiffOnDiffEqPred (h i) ∧ Z.IsMvpolyPolyNormExistsPred a (fun p => m * w p + τ * m * Real.log (1 + matrixNormSumDef p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∑ i, c i * h i p = 0) → c = 0

def IsDerivTotDegNormExistsPred : Prop := ∀ (n N e a : ℕ) (Z : CombinatoricsGraphNs30 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e) → ∃ E E' : ℕ, ∀ (h : Space2 n × ℂ → ℂ) (w : Space2 n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.IsDiffOnDiffEqPred h → Z.IsMvpolyPolyNormExistsPred a w h →
    (∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + j * Real.log (1 + matrixNormSumDef p.1) - i * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p))) → ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
      ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * h p‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ i ≤ B * (1 + matrixNormSumDef p.1) ^ (j + E')

def IsMvpolyPolyLinIndepEventuallyPred2 : Prop := ∀ (n N e b : ℕ) (Z : CombinatoricsGraphNs30 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space2 n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e) → Z.IsMatrixLinearExistsPred520 w →
  (∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p ≤ A + a * Real.log (1 + matrixNormSumDef p.1) - b * Real.log (matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
        ‖abelianHeightsDef_36 (S i) p‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ (b * m) ≤ B * (1 + matrixNormSumDef p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end Arithmetic2.Hyperbolic
