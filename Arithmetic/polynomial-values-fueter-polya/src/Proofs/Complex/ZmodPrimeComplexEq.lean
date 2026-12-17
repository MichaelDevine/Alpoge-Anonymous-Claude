module

public import Proofs.Complex.ZmodComplexSum
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace ZMod

private theorem zmod_sum_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    ∑ x : (ZMod p)ˣ, f x = ∑ x : ZMod p, f x - f 0 := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) f (Finset.mem_univ 0),
    add_sub_cancel_right]
  exact Finset.sum_bij' (fun x _ => (x : ZMod p))
    (fun y hy => Units.mk0 y (Finset.ne_of_mem_erase hy)) (by simp) (by simp) (by simp)
    (by simp) (by simp)

theorem eq_of_zmod_prime_lem_11 {p : ℕ} [Fact p.Prime] {h : ZMod p} (hh : h ≠ 0) :
    zmodComplexSumDef_4 p h 0 = -1 := by
  have hsum : ∑ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (x * h) = 0 := by
    simp [AddChar.sum_mulShift h (isPrimitive_stdAddChar p), hh]
  simp only [zmodComplexSumDef_4, zero_mul, add_zero]
  rw [zmod_sum_eq_of_prime_lem_2 (fun y => (stdAddChar : AddChar (ZMod p) ℂ) (h * y))]
  simp only [mul_comm h, hsum, zero_mul, AddChar.map_zero_eq_one, zero_sub]

theorem eq_of_zmod_prime_lem_18 {p : ℕ} [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0) :
    zmodComplexSumDef_4 p 0 k = -1 := by
  rw [eq_of_zmod_lem_235]
  exact eq_of_zmod_prime_lem_11 hk

end ZMod
