module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure ConvexMeasureNs2232 (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  IsCombinatoricsGraphLePred68 : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma abelian_heights_le_lem_58 (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma core_arithmetic_le_lem_104 {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    ConvexMeasureNs2232 c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have core_arithmetic_ne_lem_176 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact core_arithmetic_eq_lem_192 (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (abelian_heights_le_lem_58 c I).trans (core_arithmetic_eq_lem_192 (by omega))
  have matrix_linear_ne_zero_lem_38 : 2 ≤ z := le_trans (core_arithmetic_eq_lem_192 hI : 2 ^ 1 ≤ _) (core_arithmetic_ne_lem_176.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨matrix_linear_ne_zero_lem_38⟩
  have submoduleDef_176 : z ≤ z ^ 1 := (pow_one z).ge
  have core_arithmetic_eq_of_matrix_lem_184 : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans core_arithmetic_ne_lem_176
  have sum_prop_of_coeff_lem : d * 2 ≤ z ^ (d + 2) := abs_eq_lem_82 (core_arithmetic_le_lem_1094 _) (core_arithmetic_le_lem_1094 _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (core_arithmetic_le_lem_1202 h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact core_arithmetic_eq_lem_192 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨matrix_linear_ne_zero_lem_38, fun α hα => ?_, core_arithmetic_ne_lem_176.trans_eq (pow_one z), top (abs_eq_lem_82 (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 c) core_arithmetic_eq_of_matrix_lem_184) sum_prop_of_coeff_lem) submoduleDef_176) (by omega),
    top (abs_eq_lem_82 (abs_eq_lem_82 (abs_eq_lem_82 zc (core_arithmetic_le_lem_1094 c)) sum_prop_of_coeff_lem) (core_arithmetic_le_lem_4540 submoduleDef_176 le_rfl)) (by omega),
    top (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 c) core_arithmetic_ne_lem_176) submoduleDef_176) (by omega), top (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 d) sum_prop_of_coeff_lem) submoduleDef_176) (by omega),
    top (core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4540 (abs_eq_lem_82 zc (core_arithmetic_le_lem_4540 submoduleDef_176 le_rfl)) (core_arithmetic_le_lem_1094 1)) (abs_eq_lem_82 (core_arithmetic_le_lem_1094 d) (abs_eq_lem_82 (core_arithmetic_le_lem_1094 2) submoduleDef_176))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (abelian_heights_le_lem_58 c I) (le_trans ?_ (core_arithmetic_eq_lem_192 (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma exp_eventually_lem_18 {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (core_arithmetic_eq_lem_192 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (abelian_heights_le_lem_58 c I)
    (by positivity)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
