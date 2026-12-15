import Proofs.PolynomialRings.DConvexMeasureNs1494

noncomputable section
namespace Arithmetic2.D
open Polynomial

def linearRecurrenceDef_156 {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def PolynomialRingsNs1498 (p a N : ℕ) : ℕ := p * (a * N + 2)

def MatrixCoeffNatDegStruct : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  ConvexMeasureNs1494 a (a * N : ℕ) G → ConvexMeasureNs1494 a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def TensorLiouvilleNs20 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (matrix_det_sum_eq_lem G ^ p)))))

def PrimeStruct2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' ∧ CoreArithmeticNs3798 p a N ((linear_recurrence_eq_lem_486 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def PrimeStruct8 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, linearRecurrenceDef_156 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' ∧ CoreArithmeticNs3798 p a N (linear_recurrence_eq_lem_486 p N : ℤ) R R' ∧
      linearRecurrenceDef_156 R t0 s0 + linearRecurrenceDef_156 R' t0 s0 * t1 ≠ 0

def PrimeStruct28 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' → CoreArithmeticNs3798 p a N 0 R R' →
    ∃ q' h_step_hyp_59804 h_step_hyp_35726 : K[X][X], CoreArithmeticNs42 p G b c Δ q' h_step_hyp_59804 h_step_hyp_35726 R R' ∧ ConvexMeasureNs1494 a (PolynomialRingsNs1498 p a N : ℕ) q' ∧
      ConvexMeasureNs1494 a ((PolynomialRingsNs1498 p a N : ℤ) - (a + 1) * p) h_step_hyp_59804 ∧ ConvexMeasureNs1494 a ((PolynomialRingsNs1498 p a N : ℤ) - 2 * p) h_step_hyp_35726

end Arithmetic2.D
