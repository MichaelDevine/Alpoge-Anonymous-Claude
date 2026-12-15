import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex

private theorem core_arithmetic_eq_lem_2686 (z : ℂ) (m : ℤ) : ex (z + m) = ex z := by
  simp only [ex, mul_add, Complex.exp_add]
  have h : Complex.exp (2 * Real.pi * I * m) = 1 := by
    rw [show (2 * Real.pi * I * m : ℂ) = m * (2 * Real.pi * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h, mul_one]

private theorem core_arithmetic_eq_lem_25236 {g L : ℕ} (y k : PolynomialRingsNs1822 g → ℤ) (n : Fin g → ℤ) :
    (fun j => (((n + fun j => 2 * (L : ℤ) * k (.inr j)) j : ℤ) : ℂ) -
        ((y (.inr j) : ℂ) / L + 2 * L * k (.inr j))) =
      fun j => (n j : ℂ) - (y (.inr j) : ℂ) / L := by
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

private theorem core_arithmetic_eq_lem_22008 {g L : ℕ} (τ : ArtinGaloisNs1088 g) (y k : PolynomialRingsNs1822 g → ℤ) (hL : 0 < L) (n : Fin g → ℤ) :
    matrixLinearDef_320 τ (fun i => (y i : ℂ) / L + 2 * L * k i) (n + fun j => 2 * (L : ℤ) * k (.inr j)) =
      matrixLinearDef_320 τ (fun i => (y i : ℂ) / L) n := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have key : ∀ (E E' : ℂ) (m : ℤ), E' = E + m → ex E' = ex E := by
    rintro E E' m rfl
    exact core_arithmetic_eq_lem_2686 E m
  simp only [matrixLinearDef_320, core_arithmetic_eq_lem_25236]
  refine key _ _ (∑ j, (2 * L * n j * k (.inl j) - y (.inr j) * k (.inl j) + k (.inr j) * y (.inl j) +
    2 * L ^ 2 * k (.inr j) * k (.inl j))) ?_
  rw [add_assoc, add_assoc, add_assoc]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

theorem core_arithmetic_eq_lem_20048 : IsComplexAnalyticLtPred := by
  intro g L τ y k hL
  set c : Fin g → ℤ := fun j => 2 * (L : ℤ) * k (.inr j)
  constructor
  · rw [artinGaloisDef_1422, artinGaloisDef_1422, ← (Equiv.addRight c).tsum_eq]
    simp only [Equiv.coe_addRight]
    exact tsum_congr fun n => core_arithmetic_eq_lem_22008 τ y k hL n
  · funext j
    rw [sumDef_598, sumDef_598, ← (Equiv.addRight c).tsum_eq]
    simp only [Equiv.coe_addRight]
    refine tsum_congr fun n => ?_
    rw [core_arithmetic_eq_lem_22008 τ y k hL n]
    congr 1
    exact congrFun (core_arithmetic_eq_lem_25236 (L := L) y k n) j

end MatrixLinearNs2372.MatrixLinearNs1428
