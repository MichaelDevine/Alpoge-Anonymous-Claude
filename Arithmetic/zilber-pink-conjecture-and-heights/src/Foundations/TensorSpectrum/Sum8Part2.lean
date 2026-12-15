module
public import Foundations.TensorSpectrum.ConvexMeasure16Part2
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace TensorSpectrum
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def sumDef_8 (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma zmod_eq_lem_448 (x x' y : BitHypercube n) : walshHadamardMatrix K n (x + x') y = walshHadamardMatrix K n x y * walshHadamardMatrix K n x' y := by
  simp only [walshHadamardMatrix, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma core_arithmetic_eq_lem_20110 (x y : BitHypercube n) : walshHadamardMatrix K n x y = walshHadamardMatrix K n y x := by
  simp only [walshHadamardMatrix, mul_comm]
lemma core_arithmetic_exists_lem_736 (x y y' : BitHypercube n) : walshHadamardMatrix K n x (y + y') = walshHadamardMatrix K n x y * walshHadamardMatrix K n x y' := by
  rw [core_arithmetic_eq_lem_20110, zmod_eq_lem_448, core_arithmetic_eq_lem_20110 y, core_arithmetic_eq_lem_20110 y']
lemma core_arithmetic_exists_lem_720 (x y : BitHypercube n) : ∃ b, walshHadamardMatrix K n x y = sumDef_8 K b := by
  rcases neg_one_pow_eq_or K (∑ i, x i * y i).val with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]
lemma core_arithmetic_eq_lem_19676 (x y : BitHypercube n) : walshHadamardMatrix K n x y * walshHadamardMatrix K n x y = 1 := by
  simp only [walshHadamardMatrix, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma sum_eq_lem_2300 (h2 : (2:K) ≠ 0) (x y : BitHypercube n) :
    ∑ t, (2 ^ n)⁻¹ * walshHadamardMatrix K n x t * walshHadamardMatrix K n t y = propIndicator (x = y) := by
  simp only [mul_assoc, core_arithmetic_eq_lem_20110 _ y, ← zmod_eq_lem_448, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [zmod_eq_lem_448, core_arithmetic_eq_lem_19676, Fintype.card_fun, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : walshHadamardMatrix K n (x + y) (Pi.single i 1) = -1 := by
    simp [walshHadamardMatrix, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : BitHypercube n)) (walshHadamardMatrix K n (x + y))
  simp only [Equiv.coe_addRight, core_arithmetic_exists_lem_736, he, mul_neg_one, sum_neg_distrib] at hS
  have : (2:K) * ∑ t, walshHadamardMatrix K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, propIndicator, hxy]

end TensorSpectrum
