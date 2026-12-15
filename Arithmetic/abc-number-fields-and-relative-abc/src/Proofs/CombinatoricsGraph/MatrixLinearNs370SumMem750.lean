module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4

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
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem abs_sum_le_lem_198 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_mem_lem_880 {x : M.F} {R : ℕ} (h : ConvexMeasureNs836 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem sum_mem_lem_1492 {x : M.F} {c : ℕ} (h : ConvexMeasureNs836 x c) :
    ∑ j ∈ Finset.range (2 * c), (M.mass_2 - matrixLinearDef_900 (x.step (c - j))) = polynomialRingsDef_558 x c := by
  rw [Finset.sum_sub_distrib, ← h.integral_eq_lem_234, polynomialRingsDef_558]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem sum_mem_lem_714 {x : M.F} {c : ℕ} (h : ConvexMeasureNs836 x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.mass_2 - matrixLinearDef_900 (x.step (c - j))) = matrixPrimeZmodDef x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * matrixLinearDef_900 (x.step (c - j)) =
      (2 * c - 1) * (x.integrable_integral_eq_of_tendsto_lem + c * M.mass_2) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * matrixLinearDef_900 (x.step (c - j)) := by
    rw [h.integral_eq_lem_234, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [matrixPrimeZmodDef, h.finrank_abs_zmod_eq_lem, e, abs_sum_le_lem_198]
  push_cast
  ring

theorem sum_mem_lem_1460 {x : M.F} {c : ℕ} (h : ConvexMeasureNs836 x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.mass_2 - matrixLinearDef_900 (x.step (c - j))) =
      q * polynomialRingsDef_558 x c - matrixPrimeZmodDef x c := by
  rw [sum_mem_lem_750, ← sum_mem_lem_1492 h, ← sum_mem_lem_714 h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [sum_mem_lem_880 h (by linarith), ConvexMeasureNs826.mass_2, sub_self, mul_zero]

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
