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
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le I

lemma core_arithmetic_le_lem_104 {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    ConvexMeasureNs2232 c d a I (2 ^ ((c + 3) * I)) := by
  set z := 2 ^ ((c + 3) * I) with hz
  have h_card_ne_zero_hyp_2 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact core_arithmetic_eq_lem_192 (by nlinarith)
  have hc1 : c ^ I ≤ z ^ 1 :=
    (abelian_heights_le_lem_58 c I).trans (by rw [pow_one, hz]; exact core_arithmetic_eq_lem_192 (by nlinarith))
  have h2 : 2 ≤ z ^ 1 := (core_arithmetic_eq_lem_192 hI).trans h_card_ne_zero_hyp_2
  haveI : Fact (2 ≤ z) := ⟨z.pow_one ▸ h2⟩
  have has_deriv_eq_lem_62 : d * 2 ≤ z ^ (d + 1) := abs_eq_lem_82 (core_arithmetic_le_lem_1094 d) h2
  have top : ∀ {t i}, t ≤ z ^ i → (_ : i ≤ 2 * c + 2 * d + 20 := by omega) → t ≤ 2 ^ (a * I) :=
    fun h hi =>
    h.trans (by rw [hz, ← pow_mul]; exact core_arithmetic_eq_lem_192 (by nlinarith [Nat.mul_le_mul_left (c + 3) hi]))
  refine ⟨this.out, fun α hα => ?_, z.pow_one ▸ h_card_ne_zero_hyp_2,
    top (abs_eq_lem_82 (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 c) (Nat.lt_two_pow_self.le.trans h_card_ne_zero_hyp_2)) has_deriv_eq_lem_62) z.pow_one.ge),
    top (abs_eq_lem_82 (abs_eq_lem_82 (abs_eq_lem_82 hc1 (core_arithmetic_le_lem_1094 c)) has_deriv_eq_lem_62) (core_arithmetic_le_lem_4540 z.pow_one.ge le_rfl)),
    top (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 c) h_card_ne_zero_hyp_2) z.pow_one.ge), top (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 d) has_deriv_eq_lem_62) z.pow_one.ge),
    top (core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4540 (core_arithmetic_le_lem_4540 (abs_eq_lem_82 hc1 (core_arithmetic_le_lem_4540 z.pow_one.ge le_rfl)) z.pow_zero.ge)
      (abs_eq_lem_82 (core_arithmetic_le_lem_1094 d) (abs_eq_lem_82 h2 z.pow_one.ge))) le_rfl)⟩
  calc c ^ I * (α + 2) ≤ 2 ^ (c * I) * 2 ^ (I + 1) :=
        Nat.mul_le_mul (abelian_heights_le_lem_58 c I) (by have := core_arithmetic_eq_lem_192 hI; rw [pow_succ]; omega)
    _ ≤ z := by rw [hz, ← pow_add]; exact core_arithmetic_eq_lem_192 (by nlinarith)

lemma exp_eventually_lem_18 {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y)
    (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have hy0 : 0 < α * y := Nat.mul_pos (by omega) hy
  have hT : α ^ 2 * y * 2 ^ (c * I) * 2 ^ (f * I) ≤ 2 ^ T' := by
    rw [mul_assoc _ (2 ^ (c * I)), ← pow_add, ← add_mul]
    exact (Nat.mul_le_mul_left _ (core_arithmetic_eq_lem_192 (Nat.mul_le_mul_right I ha))).trans h
  have hf : f * I ≤ T' := (pow_le_pow_iff_right₀ one_lt_two).1
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans hT)
  refine ⟨T' - f * I, by omega, ?_⟩
  calc c ^ I * (2 * α * y) ≤ 2 ^ (c * I) * (2 * α * y) :=
        Nat.mul_le_mul_right _ (abelian_heights_le_lem_58 c I)
    _ < α ^ 2 * y * 2 ^ (c * I) := by
      rw [mul_comm]; exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ ≤ _ := le_of_mul_le_mul_right (a := 2 ^ (f * I))
      (by rwa [← pow_add, Nat.sub_add_cancel hf]) (by positivity)
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
