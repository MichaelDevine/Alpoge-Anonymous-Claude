import Proofs.NumberField.NumberFieldMvpolyCoeff

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
namespace NumberFieldMvpolyNs29
open aux_sym_4249 MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem aux_lem_237 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem aux_sym_2555 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem aux_decl_294 {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem aux_sym_3753 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem aux_sym_5406 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using aux_sym_3753
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (aux_lem_237 _ _).trans (mul_le_mul_of_nonneg_right ih (aux_sym_2555 _))

end House

end NumberFieldMvpolyNs29

end aux_sym_5167
