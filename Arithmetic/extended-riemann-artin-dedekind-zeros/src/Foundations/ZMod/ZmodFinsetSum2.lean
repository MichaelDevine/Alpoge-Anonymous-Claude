module
public import Foundations.Finset.FinsetCardSum5
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace aux_sym_6343
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def aux_sym_178 (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma aux_eq_lem_6318 (x x' y : zmodDef n) : auxDef_998 K n (x + x') y = auxDef_998 K n x y * auxDef_998 K n x' y := by
  simp only [auxDef_998, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma aux_eq_lem_12954 (x y : zmodDef n) : auxDef_998 K n x y = auxDef_998 K n y x := by
  simp only [auxDef_998, mul_comm]
lemma aux_eq_lem_8736 (x y y' : zmodDef n) : auxDef_998 K n x (y + y') = auxDef_998 K n x y * auxDef_998 K n x y' := by
  rw [aux_eq_lem_12954, aux_eq_lem_6318, aux_eq_lem_12954 y, aux_eq_lem_12954 y']
lemma aux_eq_lem_8595 (x y : zmodDef n) : ∃ b, auxDef_998 K n x y = aux_sym_178 K b := by
  rcases neg_one_pow_eq_or K (∑ i, x i * y i).val with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]
lemma aux_eq_lem_12682 (x y : zmodDef n) : auxDef_998 K n x y * auxDef_998 K n x y = 1 := by
  simp only [auxDef_998, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma sum_eq_lem_814 (h2 : (2:K) ≠ 0) (x y : zmodDef n) :
    ∑ t, (2 ^ n)⁻¹ * auxDef_998 K n x t * auxDef_998 K n t y = aux_sym_294 (x = y) := by
  simp only [mul_assoc, aux_eq_lem_12954 _ y, ← aux_eq_lem_6318, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [aux_eq_lem_6318, aux_eq_lem_12682, Fintype.card_fun, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : auxDef_998 K n (x + y) (Pi.single i 1) = -1 := by
    simp [auxDef_998, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : zmodDef n)) (auxDef_998 K n (x + y))
  simp only [Equiv.coe_addRight, aux_eq_lem_8736, he, mul_neg_one, sum_neg_distrib] at hS
  have : (2:K) * ∑ t, auxDef_998 K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, aux_sym_294, hxy]

end aux_sym_6343
