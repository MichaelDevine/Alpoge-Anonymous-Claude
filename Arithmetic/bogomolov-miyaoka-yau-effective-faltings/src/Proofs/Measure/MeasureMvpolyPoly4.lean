import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

variable {n : ℕ}

def aux_sym_636 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : AuxStruct22 n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure aux_sym_280 (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  aux_sym_8326 : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  aux_sym_2307 : aux_sym_8326 ≠ 0
  aux_sym_1393 : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C aux_sym_8326

namespace aux_sym_280
variable (Z : aux_sym_280 n)

def aux_sym_8060 : Set (AuxStruct22 n × ℂ) := {p | aux_sym_636 Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.aux_sym_8326 ≠ 0}

def auxDef_2664 (U : Set (AuxStruct22 n)) (t : AuxStruct22 n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.aux_sym_8060

def complexDerivDef_10 (h : AuxStruct22 n × ℂ → ℂ) : Prop := ∀ U t, Z.auxDef_2664 U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def aux_sym_10411 (a : ℕ) (ξ : AuxStruct22 n) : ℝ := (‖MvPolynomial.eval ξ Z.aux_sym_8326‖ / (2 + aux_sym_1914 ξ) ^ a) ^ a

def complexDef_258 (w : AuxStruct22 n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.auxDef_2664 U t → AuxNs4801 U (fun ξ => w (ξ, t ξ)) ∧ auxDef_12526 U fun ξ => w (ξ, t ξ)

def complexDistDef_25 (w : AuxStruct22 n × ℂ → ℝ) : Prop := ∀ U t, Z.auxDef_2664 U t → AuxNs4801 U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, auxDef_2736 (ball y r) c fun ξ => w (ξ, t ξ)

def complexNormNnrealDef (a : ℕ) (w : AuxStruct22 n × ℂ → ℝ) (h : AuxStruct22 n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.auxDef_2664 U t →
  aux_sym_127 U (fun ξ => Z.aux_sym_10411 a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def aux_sym_177 {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : AuxStruct22 n × ℂ) : ι → ℂ :=
  fun i => aux_sym_636 (S i) p / MvPolynomial.eval p.1 Z.aux_sym_8326 ^ e

end aux_sym_280

def AuxNs5779 : Prop := ∀ (n N e : ℕ) (Z : aux_sym_280 n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.aux_sym_8060.Nonempty ∧ (∀ p ∈ Z.aux_sym_8060, ∀ U t, Z.auxDef_2664 U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.aux_sym_8060] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.aux_sym_8060, Z.aux_sym_10411 a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + aux_sym_1914 p.1) ^ a ∧ ∃ t, Z.auxDef_2664 (ball p.1 (Z.aux_sym_10411 a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.aux_sym_10411 a p.1), ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ ∧
      ‖Z.aux_sym_177 S e (ξ, t ξ) - Z.aux_sym_177 S e p‖ ≤ 1 / 2

def complexDef_281 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n), ∃ (Ω : Set (AuxStruct22 (n + 1))) (root : AuxStruct22 (n + 1) → ℂ) (a : ℕ),
  compactDef_5 Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.aux_sym_8060 ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.aux_sym_8060, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.aux_sym_10411 a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def complexDistNormDef_13 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n), ∃ a : ℕ, ∀ (U : Set (AuxStruct22 n)) (t : AuxStruct22 n → ℂ) (y₀ : AuxStruct22 n)
  (r : ℝ), Z.auxDef_2664 U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : AuxStruct22 n × ℂ → ℝ) (l : ℝ) (g : AuxStruct22 n → ℂ),
    Z.complexDef_258 w → 0 < l → auxDef_8083 (ball y₀ r) g → ∃ h, Z.complexDerivDef_10 h ∧
      Z.complexNormNnrealDef a (fun p => w p + l * Real.log (1 + aux_sym_1914 p.1)) h ∧
      ENNReal.ofReal l * aux_sym_127 (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ)) ≤
        C * aux_sym_127 (ball y₀ r) (fun ξ => aux_sym_1914 fun j => aux_sym_1609 g ξ (aux_decl_1015 j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + aux_sym_1914 ξ))

def mvpolyPolyComplexDef_7 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n), ∃ e : ℕ, ∀ h, Z.complexDerivDef_10 h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.aux_sym_8060, ‖h p‖ ≤ B * (1 + aux_sym_1914 p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.aux_sym_8060, aux_sym_636 S p = MvPolynomial.eval p.1 Z.aux_sym_8326 ^ e * h p

def complexEventuallyFilterDef_4 : Prop := ∀ (n : ℕ) (Z : aux_sym_280 n) (w : AuxStruct22 n × ℂ → ℝ), 0 < n → Z.complexDistDef_25 w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → AuxStruct22 n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.complexDerivDef_10 (h i) ∧ Z.complexNormNnrealDef a (fun p => m * w p + τ * m * Real.log (1 + aux_sym_1914 p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.aux_sym_8060, ∑ i, c i * h i p = 0) → c = 0

def mvpolyEvalDef_2 : Prop := ∀ (n N e a : ℕ) (Z : aux_sym_280 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.aux_sym_8326 ^ e) → ∃ E E' : ℕ, ∀ (h : AuxStruct22 n × ℂ → ℂ) (w : AuxStruct22 n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.complexDerivDef_10 h → Z.complexNormNnrealDef a w h →
    (∀ p ∈ Z.aux_sym_8060, w p ≤ A + j * Real.log (1 + aux_sym_1914 p.1) - i * Real.log (aux_sym_1914 (Z.aux_sym_177 X e p))) → ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060,
      ‖MvPolynomial.eval p.1 Z.aux_sym_8326 ^ E * h p‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 X e p) ^ i ≤ B * (1 + aux_sym_1914 p.1) ^ (j + E')

def mvpolyPolyLinIndepDef_2 : Prop := ∀ (n N e b : ℕ) (Z : aux_sym_280 n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : AuxStruct22 n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.aux_sym_8326 ^ e) → Z.complexDistDef_25 w →
  (∀ p ∈ Z.aux_sym_8060, w p ≤ A + a * Real.log (1 + aux_sym_1914 p.1) - b * Real.log (aux_sym_1914 (Z.aux_sym_177 X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060,
        ‖aux_sym_636 (S i) p‖ ^ 2 * aux_sym_1914 (Z.aux_sym_177 X e p) ^ (b * m) ≤ B * (1 + aux_sym_1914 p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end aux_sym_5167.AuxNs5459
