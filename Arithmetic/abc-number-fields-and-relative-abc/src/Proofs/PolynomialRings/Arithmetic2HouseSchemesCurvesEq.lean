import Proofs.PolynomialRings.Arithmetic2MvpolyPolySupp

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
namespace WittSubspaceHouseNs
open PlacedTensorLiouville MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem schemes_curves_eq_lem_22 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem sum_le_lem_332 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem abs_sum_ne_zero_lem {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem matrix_linear_le_lem_796 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem deriv_coeff_nat_deg_le_lem_6 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using matrix_linear_le_lem_796
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (schemes_curves_eq_lem_22 _ _).trans (mul_le_mul_of_nonneg_right ih (sum_le_lem_332 _))

end House

end WittSubspaceHouseNs

end Arithmetic2
