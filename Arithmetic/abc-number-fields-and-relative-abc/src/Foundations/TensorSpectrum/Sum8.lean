module
public import Foundations.TensorSpectrum.ConvexMeasure16
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace TensorSpectrum
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def sumDef_8 (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma zmod_eq_lem_448 (x x' y : BitHypercube n) : walshHadamardMatrix K n (x + x') y = walshHadamardMatrix K n x y * walshHadamardMatrix K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [walshHadamardMatrix, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma core_arithmetic_eq_lem_20110 (x y : BitHypercube n) : walshHadamardMatrix K n x y = walshHadamardMatrix K n y x := by simp only [walshHadamardMatrix, mul_comm]
lemma core_arithmetic_exists_lem_736 (x y y' : BitHypercube n) : walshHadamardMatrix K n x (y + y') = walshHadamardMatrix K n x y * walshHadamardMatrix K n x y' := by
  simp only [core_arithmetic_eq_lem_20110 x, zmod_eq_lem_448]
lemma core_arithmetic_exists_lem_720 (x y : BitHypercube n) : ∃ b, walshHadamardMatrix K n x y = sumDef_8 K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma core_arithmetic_eq_lem_19676 (x y : BitHypercube n) : walshHadamardMatrix K n x y * walshHadamardMatrix K n x y = 1 := by
  obtain ⟨b, h⟩ := core_arithmetic_exists_lem_720 (K := K) x y; cases b <;> simp [h, sumDef_8]
lemma sum_eq_lem_2300 (h2 : (2:K) ≠ 0) (x y : BitHypercube n) :
    ∑ t, (2 ^ n)⁻¹ * walshHadamardMatrix K n x t * walshHadamardMatrix K n t y = propIndicator (x = y) := by
  simp only [mul_assoc, ← mul_sum, core_arithmetic_eq_lem_20110 _ y]
  by_cases h : x = y
  · simp [h, core_arithmetic_eq_lem_19676, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : walshHadamardMatrix K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [walshHadamardMatrix, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => walshHadamardMatrix K n (x + y) t
  simp only [Equiv.coe_addRight, core_arithmetic_exists_lem_736, e, ← sum_mul] at this
  simp only [← zmod_eq_lem_448, h, core_arithmetic_iff_lem_920]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, walshHadamardMatrix K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end TensorSpectrum
