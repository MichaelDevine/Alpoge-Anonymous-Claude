module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.CoreArithmeticNs134IntegralLe102

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem core_arithmetic_eq_lem_21612 {C : ℝ} (hC : 96 ≤ C) : d.IsLogLePred24 C := by
  intro y z δ R hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixPrimeDef_8 ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.matrix_card_le_lem_2 hS hS'
    simpa using this
  have hm := d.log_sum_le_of_prime_lem_36 hδ hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz (fun S => d.deg S) (convex_measure_eq_zero_lem_538 d) (convex_measure_eq_zero_lem_178 d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold ConvexMeasureNs62.logPrimeSumDef_4 ConvexMeasureNs62.D
  nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
