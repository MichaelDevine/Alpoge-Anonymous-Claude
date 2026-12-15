module

public import Proofs.CoreArithmetic.ZModSumZmodZmod
public import Proofs.CombinatoricsGraph.CombinatoricsGraphEq

@[expose] public section

namespace ZMod

private lemma zmod_prop_of_sum_lem (n : ℕ) [NeZero n] (a b : ZMod n) :
    (starRingEnd ℂ) (sumZmodZmodDef_6 n a b) =
      ∑ x : (ZMod n)ˣ, stdAddChar (-(a * (x : ZMod n) + b * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) := by
  rw [sumZmodZmodDef_6, map_sum]
  simp_rw [← AddChar.map_neg_eq_conj]

private lemma zmod_prop_of_norm_sum_lem (n : ℕ) [NeZero n] (a b : ZMod n) :
    ((‖sumZmodZmodDef_6 n a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ x : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ,
        stdAddChar (a * (((x.1 : ZMod n) + (x.2.1 : ZMod n)) -
          ((x.2.2.1 : ZMod n) + (x.2.2.2 : ZMod n)))) *
        stdAddChar (b * ((((x.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.1⁻¹ : (ZMod n)ˣ) : ZMod n)) -
          (((x.2.2.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.2.2⁻¹ : (ZMod n)ˣ) : ZMod n)))) := by
  have h4 : ((‖sumZmodZmodDef_6 n a b‖ ^ 4 : ℝ) : ℂ) =
      (sumZmodZmodDef_6 n a b * sumZmodZmodDef_6 n a b) *
        ((starRingEnd ℂ) (sumZmodZmodDef_6 n a b) * (starRingEnd ℂ) (sumZmodZmodDef_6 n a b)) := by
    have h := Complex.mul_conj' (sumZmodZmodDef_6 n a b)
    push_cast
    linear_combination (-(sumZmodZmodDef_6 n a b * (starRingEnd ℂ) (sumZmodZmodDef_6 n a b)) -
      (‖sumZmodZmodDef_6 n a b‖ : ℂ) ^ 2) * h
  rw [h4, zmod_prop_of_sum_lem, sumZmodZmodDef_6]
  simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ =>
    Finset.sum_congr rfl fun x₄ _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring


theorem card_norm_eq_of_sum_lem (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ∑ b : ZMod n, ‖sumZmodZmodDef_6 n a b‖ ^ 4 =
      (n : ℝ) ^ 2 * (combinatoricsGraphDef_284 (ZMod n)).card := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, zmod_prop_of_norm_sum_lem]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar n), ZMod.card]
  rw [combinatoricsGraphDef_284, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sub_eq_zero]
  split_ifs <;> simp_all [sq]

end ZMod
