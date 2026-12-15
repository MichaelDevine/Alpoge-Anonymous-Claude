import Proofs.LinearRecurrence.DLinearRecurrence156

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial D

section
variable {K : Type} [Field K]
structure CoreArithmeticNs448 (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  wittMvpolyDef_14 : ConvexMeasureNs1494 a (a * N) G
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  ne : Δ ≠ 0
  nat_deg_eq_fld_2 : Δ.natDegree ≤ a * N * (N - 1)
  IsFinrankHasSumSumExistsPred : ConvexMeasureNs1494 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  cont_eq_lem_72 : ConvexMeasureNs1494 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  matrix_linear_le_lem_368 : matrix_det_sum_eq_lem c = matrix_det_sum_eq_lem G ^ p * submoduleDef_184 p - G ^ (p - 1) * matrix_det_sum_eq_lem G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * matrix_det_sum_eq_lem G)) →
    h.natDegree + N < Δ.natDegree

def artinGaloisDef_26 (p N : ℕ) : ℕ := p + (p + 2 * N - 1) / (2 * N)
def CoreArithmeticNs3798 (p a N : ℕ) (Δ : K[X]) (k : ℤ) (R R' : K[X][X]) : Prop :=
  ConvexMeasureNs1494 a ((p * Δ.natDegree : ℕ) - k) R ∧ ConvexMeasureNs1494 a ((p * Δ.natDegree : ℕ) - k - artinGaloisDef_26 p N) R'
end

def linear_recurrence_eq_lem_486 (p N : ℕ) : ℕ := (p + 8 * N - 1) / (8 * N)
def PolynomialRingsNs1498 (p a N : ℕ) : ℕ := p * (a * N * (N - 1) + a + 2)

def DerivPrimeStruct : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X])
  (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ →
  (∀ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' →
    CoreArithmeticNs42 p G b c Δ (convex_measure_eq_zero_lem_18 G q - derivative G * submoduleDef_184 p * core_arithmetic_eq_lem_856 + matrix_det_sum_eq_lem G * X ^ (p - 1) * qs) (convex_measure_eq_zero_lem_18 G qs) (convex_measure_eq_zero_lem_18 G core_arithmetic_eq_lem_856)
      (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') (convex_measure_eq_zero_lem_18 G R')) ∧
  (∀ w q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' → CoreArithmeticNs42 p G b c Δ (w * q) (w * qs) (w * core_arithmetic_eq_lem_856) (w * R) (w * R')) ∧
  (∀ q qs core_arithmetic_eq_lem_856 R R' q₂ h_step_hyp_47532 h_step_hyp_35366 R₂ R₂' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' → CoreArithmeticNs42 p G b c Δ q₂ h_step_hyp_47532 h_step_hyp_35366 R₂ R₂' →
    CoreArithmeticNs42 p G b c Δ (q + q₂) (qs + h_step_hyp_47532) (core_arithmetic_eq_lem_856 + h_step_hyp_35366) (R + R₂) (R' + R₂')) ∧
  CoreArithmeticNs42 p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def DerivPrimeStruct2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * convex_measure_eq_zero_lem_18 G R - R * convex_measure_eq_zero_lem_18 G R' - derivative G * submoduleDef_184 p * R' ^ 2

def TensorLiouvilleNs20 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 30 * a * N ^ 2 < p →
  p * (N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (matrix_det_sum_eq_lem G ^ p)))))

def PrimeStruct2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∃ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' ∧ CoreArithmeticNs3798 p a N Δ ((linear_recurrence_eq_lem_486 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'
def IsPolynomialRingsEqPred1256 : Prop := TensorLiouvilleNs20 → PrimeStruct2

def PrimeStruct8 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, linearRecurrenceDef_156 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' ∧ CoreArithmeticNs3798 p a N Δ (linear_recurrence_eq_lem_486 p N : ℤ) R R' ∧
      linearRecurrenceDef_156 R t0 s0 + linearRecurrenceDef_156 R' t0 s0 * t1 ≠ 0
def IsPolynomialRingsEqPred1686 : Prop := PrimeStruct2 → DerivPrimeStruct → DerivPrimeStruct2 → PrimeStruct8

def PrimeStruct28 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' → CoreArithmeticNs3798 p a N Δ 0 R R' →
    ∃ q' h_step_hyp_59804 h_step_hyp_35726 : K[X][X], CoreArithmeticNs42 p G b c Δ q' h_step_hyp_59804 h_step_hyp_35726 R R' ∧ ConvexMeasureNs1494 a (PolynomialRingsNs1498 p a N : ℕ) q' ∧
      ConvexMeasureNs1494 a ((p * Δ.natDegree + a * (N - 1) : ℕ) : ℤ) h_step_hyp_59804 ∧ ConvexMeasureNs1494 a ((PolynomialRingsNs1498 p a N : ℤ) - 2 * p) h_step_hyp_35726

end Arithmetic2.IntegralPoints
