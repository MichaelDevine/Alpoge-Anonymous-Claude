import Proofs.PolynomialRings.IntegralPointsCoreArithmeticNs448

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial
open Arithmetic2.D hiding CoreArithmeticNs448 CoreArithmeticNs3798 linear_recurrence_eq_lem_486 PolynomialRingsNs1498 DerivPrimeStruct DerivPrimeStruct2 TensorLiouvilleNs20 PrimeStruct2 PrimeStruct8 PrimeStruct28

theorem CoreArithmeticNs448.nat_deg_lt_lem_12 {K : Type} [Field K] {p a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (h : CoreArithmeticNs448 p a N G b c Δ) :
    N < Δ.natDegree := by
  obtain ⟨u, v, hR⟩ := h.R
  simpa using hR 1 (one_dvd _) (one_dvd _)

theorem matrix_linear_le_lem_2158 (p N : ℕ) (hN : N ≠ 0) : 2 * (N * artinGaloisDef_26 p N) ≤ 2 * (N * p) + p + 2 * N := by
  have h := Nat.div_mul_le_self (p + 2 * N - 1) (2 * N)
  have e : 2 * (N * artinGaloisDef_26 p N) = 2 * (N * p) + (p + 2 * N - 1) / (2 * N) * (2 * N) := by unfold artinGaloisDef_26; ring
  omega

def PrimeStruct50 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' → CoreArithmeticNs3798 p a N Δ 0 R R' →
    ∃ q' h_step_hyp_59804 h_step_hyp_35726 ρ : K[X][X], CoreArithmeticNs42 p G b c Δ q' h_step_hyp_59804 h_step_hyp_35726 R R' ∧ ConvexMeasureNs1494 a (D.PolynomialRingsNs1498 p a N : ℕ) q' ∧
      ConvexMeasureNs1494 a ((D.PolynomialRingsNs1498 p a N : ℤ) - (a + 1) * p) h_step_hyp_59804 ∧ ConvexMeasureNs1494 a ((D.PolynomialRingsNs1498 p a N : ℤ) - 2 * p) h_step_hyp_35726 ∧
      ConvexMeasureNs1494 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ ∧ G ∣ C (Δ ^ p) * q' - (R + c * ρ) ∧
      G ∣ C (Δ ^ p) * h_step_hyp_59804 - derivative G ^ p * ρ ∧ G ∣ C (Δ ^ p) * h_step_hyp_35726 - (R' + matrix_det_sum_eq_lem G ^ p * ρ)

end Arithmetic2.IntegralPoints
