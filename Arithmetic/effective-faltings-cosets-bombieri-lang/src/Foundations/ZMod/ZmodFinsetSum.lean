module
public import Foundations.Finset.FinsetCardSum2
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace aux_sym_6343
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def aux_sym_178 (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma aux_eq_lem_6318 (x x' y : zmodDef n) : auxDef_998 K n (x + x') y = auxDef_998 K n x y * auxDef_998 K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [auxDef_998, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma aux_eq_lem_12954 (x y : zmodDef n) : auxDef_998 K n x y = auxDef_998 K n y x := by simp only [auxDef_998, mul_comm]
lemma aux_eq_lem_8736 (x y y' : zmodDef n) : auxDef_998 K n x (y + y') = auxDef_998 K n x y * auxDef_998 K n x y' := by
  simp only [aux_eq_lem_12954 x, aux_eq_lem_6318]
lemma aux_eq_lem_8595 (x y : zmodDef n) : ∃ b, auxDef_998 K n x y = aux_sym_178 K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma aux_eq_lem_12682 (x y : zmodDef n) : auxDef_998 K n x y * auxDef_998 K n x y = 1 := by
  obtain ⟨b, h⟩ := aux_eq_lem_8595 (K := K) x y; cases b <;> simp [h, aux_sym_178]
lemma sum_eq_lem_814 (h2 : (2:K) ≠ 0) (x y : zmodDef n) :
    ∑ t, (2 ^ n)⁻¹ * auxDef_998 K n x t * auxDef_998 K n t y = aux_sym_294 (x = y) := by
  simp only [mul_assoc, ← mul_sum, aux_eq_lem_12954 _ y]
  by_cases h : x = y
  · simp [h, aux_eq_lem_12682, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : auxDef_998 K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [auxDef_998, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => auxDef_998 K n (x + y) t
  simp only [Equiv.coe_addRight, aux_eq_lem_8736, e, ← sum_mul] at this
  simp only [← aux_eq_lem_6318, h, aux_eq_zero_lem_1899]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, auxDef_998 K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end aux_sym_6343
