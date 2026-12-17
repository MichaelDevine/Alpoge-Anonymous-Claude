module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace ZMod

noncomputable def zmodComplexSumDef_4 (n : ℕ) [NeZero n] (h k : ZMod n) : ℂ :=
  ∑ x : (ZMod n)ˣ, stdAddChar (h * (x : ZMod n) + k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))

theorem eq_of_zmod_lem_235 (n : ℕ) [NeZero n] (h k : ZMod n) :
    zmodComplexSumDef_4 n h k = zmodComplexSumDef_4 n k h :=
  Fintype.sum_equiv (Equiv.inv _) _ _ fun x => by
    simp only [Equiv.inv_apply, inv_inv]
    rw [add_comm]

theorem eq_of_zmod_lem_21 (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (h k : ZMod n) :
    zmodComplexSumDef_4 n (u * h) k = zmodComplexSumDef_4 n h (u * k) :=
  Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x => by
    congr 1
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    linear_combination (-(k * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) * u.mul_inv

end ZMod
