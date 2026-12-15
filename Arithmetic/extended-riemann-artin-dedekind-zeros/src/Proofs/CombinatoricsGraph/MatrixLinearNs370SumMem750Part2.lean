module
public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem sum_mem_lem_750 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j => by push_cast; ring
    simp_rw [Finset.sum_range_succ (fun d => ∑ j ∈ Finset.range (d + 1), a j), ih, e, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem abs_sum_le_lem_198 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_mem_lem_880 {x : M.F} {R : ℕ} (h : ConvexMeasureNs836 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

theorem sum_mem_lem_1492 {x : M.F} {c : ℕ} (h : ConvexMeasureNs836 x c) :
    ∑ j ∈ Finset.range (2 * c), (M.mass_2 - matrixLinearDef_900 (x.step (c - j))) = polynomialRingsDef_558 x c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h.integral_eq_lem_234]
  delta polynomialRingsDef_558; push_cast; ring

theorem sum_mem_lem_714 {x : M.F} {c : ℕ} (h : ConvexMeasureNs836 x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.mass_2 - matrixLinearDef_900 (x.step (c - j))) = matrixPrimeZmodDef x c := by
  have h2 := h.finrank_abs_zmod_eq_lem
  have h4 : ∑ i ∈ Finset.range (2 * c), (2 * (c - i : ℝ) - 1) * matrixLinearDef_900 (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ Finset.range (2 * c), matrixLinearDef_900 (x.step (c - i)) -
        2 * ∑ i ∈ Finset.range (2 * c), (i : ℝ) * matrixLinearDef_900 (x.step (c - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, abs_sum_le_lem_198]
  delta matrixPrimeZmodDef; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.integral_eq_lem_234

theorem sum_mem_lem_1460 {x : M.F} {c : ℕ} (h : ConvexMeasureNs836 x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass_2 - matrixLinearDef_900 (x.step (c - j))) =
      q * polynomialRingsDef_558 x c - matrixPrimeZmodDef x c := by
  have hz : ∀ j ∈ Finset.Ico (2 * c) q, ((q : ℝ) - j) * (M.mass_2 - matrixLinearDef_900 (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [sum_mem_lem_880 h (by linarith)]
    simp only [ConvexMeasureNs826.mass_2, sub_self, mul_zero]
  rw [sum_mem_lem_750, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mem_lem_1492 h, sum_mem_lem_714 h]

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
